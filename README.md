# Sharp mass–volume thresholds for Myers–Perry black holes

[Paper (17 pages)](paper/main.pdf) · [Main theorem](MP/Physical.lean#L141) · [Inverse volume test](MP/Inverse.lean#L98) · [Proof map](docs/proof-map.md) · [Release v1.0.0](https://github.com/godot-attendant/myers-perry-volume-bounds/releases/tag/v1.0.0)

**Fix the ADM mass and the sum of the squared angular momenta. Which thermodynamic volumes can occur?** We study positive-temperature, asymptotically flat vacuum Myers–Perry black holes in spacetime dimension $D\ge6$. The spin components may be redistributed. For each solution the pressure derivative defining its volume holds the entropy and every individual angular momentum fixed.

The [volume test](MP/Inverse.lean#L98) eliminates all spin components. The attainable volumes form an interval. Its [maximum](MP/Endpoints.lean) occurs on one axis. A [minimum](MP/Balance.lean) exists exactly below the equal-spin temperature threshold. The angular contribution $4\pi\sum_i J_i^2/((D-1)M)$ is always a strict lower bound. It is the [infimum](MP/Floor.lean) exactly in odd dimension $D=2k+3$ with $w\ge k$, where $w$ is defined below.

![Six-dimensional comparison at fixed scaled spin sum and at fixed mass](docs/regions.svg)

**Reading the figure.** Green indicates $L_M>L_V$, orange $L_M<L_V$. The dark curve in each panel gives nonstatic equality. Dashed boundaries have zero temperature and are excluded. A and B have the same sum of horizon-scaled squared spins. C and D have the same mass and angular momentum norm. See page 12 for the two changes of coordinates.

## Three states at the same mass and spin norm

Write $n=D-3$, $m=D-2$ and let $\omega$ be the area of the unit $(D-2)$-sphere. With $G=1$, use

$$
\mu=\frac{16\pi M}{m\omega},\qquad
Q=\sum_i a_i^2=\left(\frac{m}{2M}\right)^2\sum_i J_i^2,\qquad
\bar V=\frac{(D-1)V}{\omega}.
$$

For $D=6$, take $\mu=8000$ and $Q=1536$. Let $a_1^2,a_2^2$ be the two positive roots of $X^2-1536X+C=0$. The [exact examples](MP/Triple.lean) give $L_M=\mu^{1/n}=20$ and $L_V=\bar V^{1/(n+2)}$.

| Outer radius | $C$ | $4\pi rT$ | Reduced volume | Ordering |
| ---: | ---: | ---: | ---: | :--- |
| 3 | 10095 | 331/2000 | 3144000 | $L_M>L_V$ |
| 4 | 7168 | 71/125 | 3200000 | $L_M=L_V$ |
| 5 | 975 | 393/400 | 3272000 | $L_M<L_V$ |

Run this from the repository root with Python 3.10 or later. Only the standard library is needed.

```sh
python scripts/volume.py --dimension 6 --mu 8000 --spin2 1536 --volume 3200000
```

The result is attainable with $r^2=16$, $s=96$ and equal lengths. The flags expect $\mu,Q,\bar V$ in that order. The [calculator](scripts/volume.py) accepts integers, decimal strings and fractions. It tests the existence of a warm realization. The same aggregate values may also be realized by an excluded zero-temperature split.

## Which signs are possible?

Put $w=Q/\mu^{2/n}$. The thresholds $\ell,u$ depend only on dimension. Page 2 defines them by two scalar equations. In six dimensions $\ell\approx3.721717$ and $u\approx3.936496$. The example has $w=96/25$.

| A state exists with | Necessary and sufficient condition |
| --- | --- |
| $L_M<L_V$ | $w>\ell$ |
| $L_M=L_V$ | $w=0$ or $\ell\le w<u$ |
| $L_M>L_V$ | $0<w<u$ |

The [fixed-total classification](MP/Phase.lean) answers a different question with $s=\sum_i(a_i/r)^2$ held fixed. Along a fixed spin ratio there are [at most two positive equalities](MP/Ray.lean). The [six-dimensional ratio window](MP/Ratio.lean) is sharp. At fixed mass, nonstatic equality or failure excludes [local affine upper support for the entropy](MP/Entropy.lean). This statement concerns thermodynamics. It gives no dynamical instability criterion.

## Reproduce

With Git, Python and a Lean toolchain manager installed, use the committed toolchain and dependency lock.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python scripts/verify.py --replay
python scripts/certificates.py
python scripts/charges.py
python scripts/crosscheck.py
python scripts/check_response.py --compare docs/evidence/response.json
python scripts/check_inverse.py --compare docs/evidence/inverse.json
python scripts/test_volume.py
```

The [verification guide](docs/verification.md) explains the fresh build, kernel replay, 285 [named proofs](docs/declarations.md) and independent calculations. See the [paper build](paper/README.md) for the vector figures and LaTeX source.

## Prior work and scope

The motivating comparison is in [Mann, Pourhassan and Dehghani, v1, pp. 11–12](https://arxiv.org/pdf/2609.14108v1#page=11). [Takata](https://github.com/nktkt/blackhole/blob/ae86a918803fed82f5235bccb3ed3b43e6489e00/BlackHole/MyersPerry.lean) already gives the one-spin threshold, the very same six-dimensional counterexample used on page 1 and a pointwise multi-spin test. [Mitty](https://github.com/bendeguz06/mitty/blob/1943ed685d28cb5e31f646a2eed6ddda10b81029/problems/myers-perry-single-spin-thermo-volumetric-inequality/writeup.tex) gives the one-spin classification and another example. We include these as benchmarks. Our questions concern the full set of compatible volumes and signs after varying the components subject to the temperature and charge constraints. No matching full classification was identified in the [search record](docs/literature.md). Priority remains unverified.

The Lean proofs begin with black-hole charge, horizon and thermodynamic laws. They include the pressure quotient along an explicit Kerr–AdS branch. The [scope statement](formalization.yaml) lists the physical inputs and paper-only steps. OpenAI Codex assisted with the research, proofs, calculations, writing, review and packaging under the direction of the publishing account [godot-attendant](https://github.com/godot-attendant). This is an AI-assisted research note without independent human peer review. [Citation metadata](CITATION.cff) identify this release. No license is granted here.
