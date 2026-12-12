"""Rebuild all proof modules without writing to the Lean or mathlib installations.

A cached installation can be provided via --mathlib and --lean-bin.
Defaults to the active Lean toolchain and the local Lake dependency tree.
This script never downloads dependencies or modifies a shared Lake project.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
VERSION = "4.36.0"
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|run_tac)\b")
SOURCE = [ROOT/"MP.lean", *sorted((ROOT/"MP").glob("*.lean"))]
AUDIT = ROOT / "Audit.lean"

def require(test, msg):
    if not test:
        raise RuntimeError(msg)

def filehash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def cmdout(command, *, cwd=ROOT, env=None):
    proc = subprocess.run([str(x) for x in command], cwd=cwd, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
                          errors="replace")
    if proc.returncode:
        print(proc.stdout, flush=True)
        raise RuntimeError(f"{Path(command[0]).name} returned {proc.returncode}")
    return proc.stdout.replace("\r\n","\n").strip()

def modules_and_names():
    byname = {str(f.relative_to(ROOT).with_suffix("")).replace(os.sep,"."):f for f in SOURCE}
    ordered, reached, active = [], set(), set()
    def visit(m):
        if m in reached:
            return
        require(m not in active, "cyclic import")
        active.add(m)
        f = byname[m]
        for dep in re.findall(r"^(?:public )?import (MP(?:\.\w+)*)$", f.read_text(encoding="utf-8"), re.M):
            visit(dep)
        active.remove(m)
        reached.add(m)
        ordered.append(f)
    visit("MP")
    require(reached == set(byname), f"unused modules: {set(byname)-reached}")
    names = []
    for f in SOURCE:
        txt = f.read_text(encoding="utf-8")
        require(not FORBIDDEN.search(txt), "review disallowed declaration or tactic in "+f.name)
        ns = []
        for line in txt.splitlines():
            if line.startswith("namespace "):
                ns += line.split()[1].split(".")
            if line.startswith("end "):
                ns = ns[:-len(line.split()[1].split("."))]
            mat = re.match(r"^(?:@\[[^\]]*\] )?(?:theorem|lemma) (\S+)",line)
            if mat:
                names.append(".".join(ns+[mat.group(1)]))
    require(not FORBIDDEN.search(AUDIT.read_text(encoding="utf-8")), "review Audit.lean")
    entries = re.findall(r"^#print axioms (\S+)$",AUDIT.read_text(encoding="utf-8"),re.M)
    require(sorted(names) == sorted(entries) and len(set(names)) == len(names),
            "Audit.lean must list every named lemma and theorem exactly once")
    return ordered,names

def check_environment(ml, leanbin):
    exe = ".exe" if os.name == "nt" else ""
    lean = leanbin/("lean"+exe)
    require(lean.is_file(), "Specify --lean-bin or install the pinned Lean toolchain")
    version = cmdout([lean,"--version"])
    require("version "+VERSION+"," in version and LEAN_REV in version, "Lean version mismatch: "+version)
    require((ml/"lake-manifest.json").is_file(), "Missing mathlib. Use lake exe cache get first.")
    def revision(p, need):
        rev = cmdout(["git","rev-parse","HEAD"],cwd=p)
        require(rev == need, "Revision mismatch for "+p.name)
        dirty = cmdout(["git","--no-optional-locks","status","--porcelain","--untracked-files=no"],cwd=p)
        require(not dirty,"Tracked dependency changes in "+p.name)
        return rev
    pins = {"mathlib": revision(ml,PIN)}
    libs = [ml/".lake/build/lib/lean"]
    local = ROOT/".lake/packages"
    for dep in json.loads((ml/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
        name = dep["name"]
        d = ml/".lake/packages"/name
        if not d.is_dir():
            d = local/name
        pins[name] = revision(d,dep["rev"])
        libs.append(d/".lake/build/lib/lean")
    require((libs[0]/"Mathlib").is_dir(), "No compiled mathlib cache")
    return lean, version, pins, [p.resolve() for p in libs if p.is_dir()]

def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--replay",action="store_true",
                        help="also replay all imports and project constants into an empty Lean kernel")
    parser.add_argument("--out", type=Path, help="write the evidence pair to a new directory, which must not already exist")
    args=parser.parse_args()
    require(args.jobs > 0, "--jobs must be positive")
    out = args.out or ROOT/".work"/("evidence-"+datetime.now().strftime("%Y%m%d-%H%M%S-%f"))
    require(not out.exists(), "Evidence directory already exists. Choose a new --out path.")
    ml = args.mathlib or ROOT/".lake/packages/mathlib"
    lb = args.lean_bin
    if lb is None:
        require(shutil.which("lean"), "Lean not found")
        lb = Path(cmdout(["lean","--print-prefix"]))/"bin"
    lean, version, pins, libs = check_environment(ml.resolve(), lb.resolve())
    ordered, names = modules_and_names()
    tracked = ordered + [AUDIT,Path(__file__).resolve(),ROOT/"lake-manifest.json",ROOT/"lakefile.toml",ROOT/"lean-toolchain"]
    hashes = {p.relative_to(ROOT).as_posix():filehash(p) for p in tracked}
    lock = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))
    require({p["name"]:p["rev"] for p in lock["packages"]} == pins,
            "Dependency trees do not match lake-manifest.json")
    require((ROOT/"lean-toolchain").read_text(encoding="utf-8").strip()=="leanprover/lean4:v"+VERSION,
            "Toolchain file mismatch")
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = str(args.jobs)
    env["PATH"] = os.pathsep.join([str(lean.parent), env.get("PATH","")])
    when = datetime.now(timezone.utc).isoformat()
    results = []
    print(version, flush=True)
    print("Pinned mathlib and dependencies checked.", flush=True)
    print(f"Source scan: {len(ordered)} modules, {len(names)} named proofs.", flush=True)
    buildParent = ROOT/".work"
    buildParent.mkdir(exist_ok=True)
    # A new directory is used on every run. No project .olean is on the input path.
    with tempfile.TemporaryDirectory(prefix="rebuild-", dir=buildParent) as tmp:
        build = Path(tmp).resolve()
        require(build.parent==buildParent.resolve(), "unexpected build location")
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [build,*libs])
        flags = [lean,f"-j{args.jobs}","-DwarningAsError=true","-DautoImplicit=false"]
        for f in ordered:
            start = time.monotonic()
            rel = f.relative_to(ROOT)
            target = build/rel.with_suffix(".olean")
            target.parent.mkdir(parents=True,exist_ok=True)
            msg = cmdout([*flags,"-o",target,rel],env=env)
            require(target.is_file(), f"missing build output for {rel}")
            if msg:
                print(msg,flush=True)
            results.append(dict(module=rel.as_posix(),sha256=filehash(f),exit=0,
                                seconds=round(time.monotonic()-start,3)))
            print(f"PASS {rel.as_posix()} ({results[-1]['seconds']:.1f}s)",flush=True)
        audit = cmdout([*flags,AUDIT.name],env=env)
        deps = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",audit)
        no_deps = re.findall(r"'([^']+)' does not depend on any axioms",audit)
        require(sorted(names)==sorted([n for n,_ in deps]+no_deps),"Incomplete axiom report")
        used = {a.strip() for _,xs in deps for a in xs.split(",") if a.strip()}
        require(used <= STANDARD, f"Unexpected axioms {used-STANDARD}")
        print(f"PASS Audit.lean ({len(names)} proofs) {sorted(used)}",flush=True)
        replay = None
        if args.replay:
            checker = lean.with_name("leanchecker"+lean.suffix)
            print("Replaying MP and all imported declarations in an empty kernel...", flush=True)
            start = time.monotonic()
            msg = cmdout([checker,"--fresh","-v","MP"],env=env)
            print(msg,flush=True)
            require("replaying MP with --fresh" in msg,"Missing kernel replay marker")
            replay = dict(command="leanchecker --fresh -v MP",stdout=msg,exit=0,
                          seconds=round(time.monotonic()-start,3))
        require(hashes == {p.relative_to(ROOT).as_posix():filehash(p) for p in tracked},
                "A project source changed during verification")
        report = dict(utc_started=when,utc_finished=datetime.now(timezone.utc).isoformat(),
                      input_sha256=hashes,
                      lean=version,git_revisions=pins,flags=flags[1:],fresh_project_dir=True,
                      modules=results,audit_sha256=filehash(AUDIT),proof_count=len(names),
                      axioms=sorted(used),kernel_replay=replay,
                      statements_sha256=hashlib.sha256((audit+"\n").encode("utf-8")).hexdigest())
    # Reserve a fresh destination after every requested check has passed.
    # Write the summary last, so an interrupted write cannot leave a stale summary.
    out.mkdir(parents=True, exist_ok=False)
    with (out/"statements-and-axioms.txt").open("x",encoding="utf-8",newline="\n") as f:
        f.write(audit+"\n")
    with (out/"verification.json").open("x",encoding="utf-8",newline="\n") as f:
        f.write(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
    print("All requested checks passed. Evidence in",out,flush=True)

if __name__ == "__main__":
    main()
