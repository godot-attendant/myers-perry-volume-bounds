# Declaration index

[Proof map](proof-map.md) · [Lean entry point](../MP.lean) · [Audit commands](../Audit.lean) · [Recorded output](evidence/statements-and-axioms.txt)

The 36 modules below contain 111 theorems, 174 lemmas, 104 definitions and one structure. Each declaration links to its source line. For each named proof the last two columns point to its individual axiom query and the recorded answer. The answer links refer to the report for this version.

[Angular](#angular) · [Balance](#balance) · [Basic](#basic) · [Boundary](#boundary) · [Charges](#charges) · [Classification](#classification) · [Conserved](#conserved) · [Deform](#deform) · [Dimension](#dimension) · [Distribution](#distribution) · [Endpoints](#endpoints) · [Entropy](#entropy) · [Floor](#floor) · [Horizon](#horizon) · [Interval](#interval) · [Inverse](#inverse) · [Isentrope](#isentrope) · [Limit](#limit) · [Means](#means) · [Phase](#phase) · [Physical](#physical) · [Range](#range) · [Ratio](#ratio) · [Ray](#ray) · [Redistribute](#redistribute) · [Reentry](#reentry) · [Result](#result) · [Signs](#signs) · [Six](#six) · [Strict](#strict) · [Threshold](#threshold) · [Triple](#triple) · [Twins](#twins) · [UnitSlice](#unitslice) · [Volume](#volume) · [Witness](#witness)

## Angular

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Angular.band`](../MP/Angular.lean#L18) | — | — |
| def | [`MP.Angular.fixed`](../MP/Angular.lean#L19) | — | — |
| def | [`MP.Angular.Pass`](../MP/Angular.lean#L21) | — | — |
| def | [`MP.Angular.Fail`](../MP/Angular.lean#L25) | — | — |
| lemma | [`MP.Angular.band_mono`](../MP/Angular.lean#L29) | [Audit](../Audit.lean#L57) | [Axioms](evidence/statements-and-axioms.txt#L316) |
| lemma | [`MP.Angular.band_limit`](../MP/Angular.lean#L37) | [Audit](../Audit.lean#L58) | [Axioms](evidence/statements-and-axioms.txt#L317) |
| lemma | [`MP.Angular.band_inverse`](../MP/Angular.lean#L42) | [Audit](../Audit.lean#L59) | [Axioms](evidence/statements-and-axioms.txt#L318) |
| lemma | [`MP.Angular.fixed.le_band`](../MP/Angular.lean#L53) | [Audit](../Audit.lean#L60) | [Axioms](evidence/statements-and-axioms.txt#L319) |
| lemma | [`MP.Angular.fixed.gt_band`](../MP/Angular.lean#L63) | [Audit](../Audit.lean#L61) | [Axioms](evidence/statements-and-axioms.txt#L320) |
| lemma | [`MP.Angular.axis_above`](../MP/Angular.lean#L77) | [Audit](../Audit.lean#L62) | [Axioms](evidence/statements-and-axioms.txt#L321) |
| lemma | [`MP.Angular.axis_below`](../MP/Angular.lean#L105) | [Audit](../Audit.lean#L63) | [Axioms](evidence/statements-and-axioms.txt#L322) |
| theorem | [`MP.Angular.fail_iff`](../MP/Angular.lean#L124) | [Audit](../Audit.lean#L64) | [Axioms](evidence/statements-and-axioms.txt#L323) |
| theorem | [`MP.Angular.pass_low`](../MP/Angular.lean#L140) | [Audit](../Audit.lean#L65) | [Axioms](evidence/statements-and-axioms.txt#L324) |
| theorem | [`MP.Angular.pass_middle`](../MP/Angular.lean#L147) | [Audit](../Audit.lean#L66) | [Axioms](evidence/statements-and-axioms.txt#L325) |

## Balance

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Spectrum.balanceTotal`](../MP/Balance.lean#L18) | — | — |
| lemma | [`MP.Spectrum.excess_lt_iff`](../MP/Balance.lean#L21) | [Audit](../Audit.lean#L69) | [Axioms](evidence/statements-and-axioms.txt#L326) |
| lemma | [`MP.Spectrum.balanceTotal_pos`](../MP/Balance.lean#L26) | [Audit](../Audit.lean#L70) | [Axioms](evidence/statements-and-axioms.txt#L327) |
| def | [`MP.Spectrum.balanceLog`](../MP/Balance.lean#L36) | — | — |
| lemma | [`MP.Spectrum.balanceLog_deriv`](../MP/Balance.lean#L39) | [Audit](../Audit.lean#L71) | [Axioms](evidence/statements-and-axioms.txt#L328) |
| lemma | [`MP.Spectrum.balance_bound`](../MP/Balance.lean#L52) | [Audit](../Audit.lean#L72) | [Axioms](evidence/statements-and-axioms.txt#L329) |
| lemma | [`MP.Spectrum.balance_mass_iff`](../MP/Balance.lean#L76) | [Audit](../Audit.lean#L73) | [Axioms](evidence/statements-and-axioms.txt#L330) |
| theorem | [`MP.Spectrum.exists_least_radius_iff`](../MP/Balance.lean#L96) | [Audit](../Audit.lean#L74) | [Axioms](evidence/statements-and-axioms.txt#L331) |
| theorem | [`MP.Spectrum.exists_least_volume_iff`](../MP/Balance.lean#L152) | [Audit](../Audit.lean#L75) | [Axioms](evidence/statements-and-axioms.txt#L332) |

## Basic

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.total`](../MP/Basic.lean#L31) | — | — |
| def | [`MP.factor`](../MP/Basic.lean#L32) | — | — |
| def | [`MP.boost`](../MP/Basic.lean#L33) | — | — |
| def | [`MP.mass`](../MP/Basic.lean#L34) | — | — |
| def | [`MP.volume`](../MP/Basic.lean#L35) | — | — |
| def | [`MP.area`](../MP/Basic.lean#L36) | — | — |
| def | [`MP.root`](../MP/Basic.lean#L38) | — | — |
| def | [`MP.massRadius`](../MP/Basic.lean#L39) | — | — |
| def | [`MP.volumeRadius`](../MP/Basic.lean#L40) | — | — |
| def | [`MP.areaRadius`](../MP/Basic.lean#L41) | — | — |
| def | [`MP.TV`](../MP/Basic.lean#L44) | — | — |
| def | [`MP.RI`](../MP/Basic.lean#L46) | — | — |
| lemma | [`MP.boost_pos`](../MP/Basic.lean#L48) | [Audit](../Audit.lean#L78) | [Axioms](evidence/statements-and-axioms.txt#L333) |
| lemma | [`MP.total_nonneg`](../MP/Basic.lean#L52) | [Audit](../Audit.lean#L79) | [Axioms](evidence/statements-and-axioms.txt#L334) |
| lemma | [`MP.factor_pos`](../MP/Basic.lean#L55) | [Audit](../Audit.lean#L80) | [Axioms](evidence/statements-and-axioms.txt#L335) |
| lemma | [`MP.root_le_iff`](../MP/Basic.lean#L58) | [Audit](../Audit.lean#L81) | [Axioms](evidence/statements-and-axioms.txt#L336) |
| theorem | [`MP.volume_le_mass_iff`](../MP/Basic.lean#L67) | [Audit](../Audit.lean#L82) | [Axioms](evidence/statements-and-axioms.txt#L337) |
| theorem | [`MP.area_le_volume_iff`](../MP/Basic.lean#L78) | [Audit](../Audit.lean#L83) | [Axioms](evidence/statements-and-axioms.txt#L338) |
| theorem | [`MP.area_le_mass_iff`](../MP/Basic.lean#L88) | [Audit](../Audit.lean#L84) | [Axioms](evidence/statements-and-axioms.txt#L339) |
| theorem | [`MP.one_add_total_le_factor`](../MP/Basic.lean#L96) | [Audit](../Audit.lean#L85) | [Axioms](evidence/statements-and-axioms.txt#L340) |
| theorem | [`MP.reverse_isoperimetric`](../MP/Basic.lean#L111) | [Audit](../Audit.lean#L86) | [Axioms](evidence/statements-and-axioms.txt#L341) |

## Boundary

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Even.big`](../MP/Boundary.lean#L18) | — | — |
| def | [`MP.Even.small`](../MP/Boundary.lean#L19) | — | — |
| def | [`MP.Even.loadAt`](../MP/Boundary.lean#L20) | — | — |
| def | [`MP.Even.cap`](../MP/Boundary.lean#L21) | — | — |
| def | [`MP.Even.den`](../MP/Boundary.lean#L22) | — | — |
| lemma | [`MP.Even.big_pos`](../MP/Boundary.lean#L24) | [Audit](../Audit.lean#L89) | [Axioms](evidence/statements-and-axioms.txt#L342) |
| lemma | [`MP.Even.den_pos`](../MP/Boundary.lean#L28) | [Audit](../Audit.lean#L90) | [Axioms](evidence/statements-and-axioms.txt#L343) |
| lemma | [`MP.Even.small_gt`](../MP/Boundary.lean#L32) | [Audit](../Audit.lean#L91) | [Axioms](evidence/statements-and-axioms.txt#L344) |
| lemma | [`MP.Even.small_le`](../MP/Boundary.lean#L37) | [Audit](../Audit.lean#L92) | [Axioms](evidence/statements-and-axioms.txt#L345) |
| lemma | [`MP.Even.edge_eq`](../MP/Boundary.lean#L40) | [Audit](../Audit.lean#L93) | [Axioms](evidence/statements-and-axioms.txt#L346) |
| lemma | [`MP.Even.load_pos`](../MP/Boundary.lean#L45) | [Audit](../Audit.lean#L94) | [Axioms](evidence/statements-and-axioms.txt#L347) |
| lemma | [`MP.Even.load_one`](../MP/Boundary.lean#L51) | [Audit](../Audit.lean#L95) | [Axioms](evidence/statements-and-axioms.txt#L348) |
| lemma | [`MP.Even.load_cont`](../MP/Boundary.lean#L55) | [Audit](../Audit.lean#L96) | [Axioms](evidence/statements-and-axioms.txt#L349) |
| theorem | [`MP.Even.load_mono`](../MP/Boundary.lean#L62) | [Audit](../Audit.lean#L97) | [Axioms](evidence/statements-and-axioms.txt#L350) |
| theorem | [`MP.Even.represent`](../MP/Boundary.lean#L77) | [Audit](../Audit.lean#L98) | [Axioms](evidence/statements-and-axioms.txt#L351) |
| lemma | [`MP.Even.boost_formula`](../MP/Boundary.lean#L94) | [Audit](../Audit.lean#L99) | [Axioms](evidence/statements-and-axioms.txt#L352) |
| def | [`MP.Even.edge`](../MP/Boundary.lean#L102) | — | — |
| lemma | [`MP.Even.edge_eq_log`](../MP/Boundary.lean#L106) | [Audit](../Audit.lean#L100) | [Axioms](evidence/statements-and-axioms.txt#L353) |
| lemma | [`MP.Even.pass_at_edge`](../MP/Boundary.lean#L117) | [Audit](../Audit.lean#L101) | [Axioms](evidence/statements-and-axioms.txt#L354) |
| lemma | [`MP.Even.den_deriv`](../MP/Boundary.lean#L128) | [Audit](../Audit.lean#L102) | [Axioms](evidence/statements-and-axioms.txt#L355) |
| def | [`MP.Even.slope`](../MP/Boundary.lean#L138) | — | — |
| lemma | [`MP.Even.edge_deriv`](../MP/Boundary.lean#L142) | [Audit](../Audit.lean#L103) | [Axioms](evidence/statements-and-axioms.txt#L356) |
| theorem | [`MP.Even.edge_cont`](../MP/Boundary.lean#L158) | [Audit](../Audit.lean#L104) | [Axioms](evidence/statements-and-axioms.txt#L357) |
| theorem | [`MP.Even.edge_anti`](../MP/Boundary.lean#L161) | [Audit](../Audit.lean#L105) | [Axioms](evidence/statements-and-axioms.txt#L358) |
| lemma | [`MP.Even.edge_one_pos`](../MP/Boundary.lean#L177) | [Audit](../Audit.lean#L106) | [Axioms](evidence/statements-and-axioms.txt#L359) |
| lemma | [`MP.Even.edge_negative_far`](../MP/Boundary.lean#L194) | [Audit](../Audit.lean#L107) | [Axioms](evidence/statements-and-axioms.txt#L360) |
| theorem | [`MP.Even.edge_unique`](../MP/Boundary.lean#L230) | [Audit](../Audit.lean#L108) | [Axioms](evidence/statements-and-axioms.txt#L361) |

## Charges

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Angular.upper`](../MP/Charges.lean#L19) | — | — |
| theorem | [`MP.Angular.classification`](../MP/Charges.lean#L24) | [Audit](../Audit.lean#L111) | [Axioms](evidence/statements-and-axioms.txt#L362) |
| def | [`MP.Angular.momentum`](../MP/Charges.lean#L55) | — | — |
| lemma | [`MP.Angular.angular_norm`](../MP/Charges.lean#L57) | [Audit](../Audit.lean#L112) | [Axioms](evidence/statements-and-axioms.txt#L363) |
| theorem | [`MP.Angular.fixed_iff_realized`](../MP/Charges.lean#L66) | [Audit](../Audit.lean#L113) | [Axioms](evidence/statements-and-axioms.txt#L364) |

## Classification

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| theorem | [`MP.six_cut`](../MP/Classification.lean#L15) | [Audit](../Audit.lean#L116) | [Axioms](evidence/statements-and-axioms.txt#L365) |
| theorem | [`MP.seven_cut`](../MP/Classification.lean#L25) | [Audit](../Audit.lean#L117) | [Axioms](evidence/statements-and-axioms.txt#L366) |
| theorem | [`MP.nine_cut`](../MP/Classification.lean#L30) | [Audit](../Audit.lean#L118) | [Axioms](evidence/statements-and-axioms.txt#L367) |
| theorem | [`MP.single_classification`](../MP/Classification.lean#L36) | [Audit](../Audit.lean#L119) | [Axioms](evidence/statements-and-axioms.txt#L368) |
| theorem | [`MP.reversal_every_high_dimension`](../MP/Classification.lean#L56) | [Audit](../Audit.lean#L120) | [Axioms](evidence/statements-and-axioms.txt#L369) |
| theorem | [`MP.tensorize`](../MP/Classification.lean#L81) | [Audit](../Audit.lean#L121) | [Axioms](evidence/statements-and-axioms.txt#L370) |
| theorem | [`MP.low_dimensions_all_spins`](../MP/Classification.lean#L97) | [Audit](../Audit.lean#L122) | [Axioms](evidence/statements-and-axioms.txt#L371) |
| theorem | [`MP.IsCut.box`](../MP/Classification.lean#L101) | [Audit](../Audit.lean#L123) | [Axioms](evidence/statements-and-axioms.txt#L372) |
| theorem | [`MP.IsCut.large_axis`](../MP/Classification.lean#L105) | [Audit](../Audit.lean#L124) | [Axioms](evidence/statements-and-axioms.txt#L373) |
| theorem | [`MP.IsCut.sharp_box`](../MP/Classification.lean#L111) | [Audit](../Audit.lean#L125) | [Axioms](evidence/statements-and-axioms.txt#L374) |
| theorem | [`MP.IsCut.sharp_total`](../MP/Classification.lean#L130) | [Audit](../Audit.lean#L126) | [Axioms](evidence/statements-and-axioms.txt#L375) |

## Conserved

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| theorem | [`MP.Angular.even_iff`](../MP/Conserved.lean#L14) | [Audit](../Audit.lean#L129) | [Axioms](evidence/statements-and-axioms.txt#L376) |
| theorem | [`MP.Angular.even_conserved`](../MP/Conserved.lean#L33) | [Audit](../Audit.lean#L130) | [Axioms](evidence/statements-and-axioms.txt#L377) |
| theorem | [`MP.Angular.odd_conserved`](../MP/Conserved.lean#L45) | [Audit](../Audit.lean#L131) | [Axioms](evidence/statements-and-axioms.txt#L378) |
| theorem | [`MP.Angular.six_conserved`](../MP/Conserved.lean#L63) | [Audit](../Audit.lean#L132) | [Axioms](evidence/statements-and-axioms.txt#L379) |
| theorem | [`MP.Angular.realize`](../MP/Conserved.lean#L77) | [Audit](../Audit.lean#L133) | [Axioms](evidence/statements-and-axioms.txt#L380) |

## Deform

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.q`](../MP/Deform.lean#L20) | — | — |
| def | [`MP.drift`](../MP/Deform.lean#L21) | — | — |
| def | [`MP.ratio`](../MP/Deform.lean#L22) | — | — |
| lemma | [`MP.drift_eq`](../MP/Deform.lean#L24) | [Audit](../Audit.lean#L136) | [Axioms](evidence/statements-and-axioms.txt#L381) |
| lemma | [`MP.drift_pos`](../MP/Deform.lean#L30) | [Audit](../Audit.lean#L137) | [Axioms](evidence/statements-and-axioms.txt#L382) |
| lemma | [`MP.ratio_pos`](../MP/Deform.lean#L34) | [Audit](../Audit.lean#L138) | [Axioms](evidence/statements-and-axioms.txt#L383) |
| lemma | [`MP.ratio_zero`](../MP/Deform.lean#L37) | [Audit](../Audit.lean#L139) | [Axioms](evidence/statements-and-axioms.txt#L384) |
| lemma | [`MP.ratio_deriv`](../MP/Deform.lean#L40) | [Audit](../Audit.lean#L140) | [Axioms](evidence/statements-and-axioms.txt#L385) |
| lemma | [`MP.binomial_two`](../MP/Deform.lean#L55) | [Audit](../Audit.lean#L141) | [Axioms](evidence/statements-and-axioms.txt#L386) |
| lemma | [`MP.ratio_lt_tangent`](../MP/Deform.lean#L70) | [Audit](../Audit.lean#L142) | [Axioms](evidence/statements-and-axioms.txt#L387) |
| def | [`MP.squares`](../MP/Deform.lean#L91) | — | — |
| def | [`MP.tilt`](../MP/Deform.lean#L92) | — | — |
| lemma | [`MP.squares_nonneg`](../MP/Deform.lean#L96) | [Audit](../Audit.lean#L143) | [Axioms](evidence/statements-and-axioms.txt#L388) |
| lemma | [`MP.tilt_zero`](../MP/Deform.lean#L99) | [Audit](../Audit.lean#L144) | [Axioms](evidence/statements-and-axioms.txt#L389) |
| theorem | [`MP.factor_tilt`](../MP/Deform.lean#L103) | [Audit](../Audit.lean#L145) | [Axioms](evidence/statements-and-axioms.txt#L390) |
| def | [`MP.newRadius`](../MP/Deform.lean#L120) | — | — |
| theorem | [`MP.mass_tilt`](../MP/Deform.lean#L123) | [Audit](../Audit.lean#L146) | [Axioms](evidence/statements-and-axioms.txt#L391) |
| theorem | [`MP.heat_tilt_cont`](../MP/Deform.lean#L131) | [Audit](../Audit.lean#L147) | [Axioms](evidence/statements-and-axioms.txt#L392) |
| def | [`MP.score`](../MP/Deform.lean#L142) | — | — |
| def | [`MP.intercept`](../MP/Deform.lean#L143) | — | — |
| lemma | [`MP.score_eq`](../MP/Deform.lean#L146) | [Audit](../Audit.lean#L148) | [Axioms](evidence/statements-and-axioms.txt#L393) |
| lemma | [`MP.intercept_tilt`](../MP/Deform.lean#L152) | [Audit](../Audit.lean#L149) | [Axioms](evidence/statements-and-axioms.txt#L394) |

## Dimension

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| lemma | [`MP.log_lower`](../MP/Dimension.lean#L13) | [Audit](../Audit.lean#L152) | [Axioms](evidence/statements-and-axioms.txt#L395) |
| theorem | [`MP.profile_dim_decrease`](../MP/Dimension.lean#L20) | [Audit](../Audit.lean#L153) | [Axioms](evidence/statements-and-axioms.txt#L396) |
| theorem | [`MP.cut_dim_decrease`](../MP/Dimension.lean#L38) | [Audit](../Audit.lean#L154) | [Axioms](evidence/statements-and-axioms.txt#L397) |
| theorem | [`MP.boosted_limit`](../MP/Dimension.lean#L45) | [Audit](../Audit.lean#L155) | [Axioms](evidence/statements-and-axioms.txt#L398) |
| theorem | [`MP.all_dimensions_iff`](../MP/Dimension.lean#L63) | [Audit](../Audit.lean#L156) | [Axioms](evidence/statements-and-axioms.txt#L399) |
| def | [`MP.asymptoticMargin`](../MP/Dimension.lean#L76) | — | — |
| lemma | [`MP.asymptotic_deriv`](../MP/Dimension.lean#L78) | [Audit](../Audit.lean#L157) | [Axioms](evidence/statements-and-axioms.txt#L400) |
| lemma | [`MP.asymptotic_iff`](../MP/Dimension.lean#L87) | [Audit](../Audit.lean#L158) | [Axioms](evidence/statements-and-axioms.txt#L401) |
| theorem | [`MP.limiting_cut`](../MP/Dimension.lean#L96) | [Audit](../Audit.lean#L159) | [Axioms](evidence/statements-and-axioms.txt#L402) |

## Distribution

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.splitSpin`](../MP/Distribution.lean#L20) | — | — |
| lemma | [`MP.split_nonneg`](../MP/Distribution.lean#L24) | [Audit](../Audit.lean#L162) | [Axioms](evidence/statements-and-axioms.txt#L403) |
| lemma | [`MP.split_total`](../MP/Distribution.lean#L29) | [Audit](../Audit.lean#L163) | [Axioms](evidence/statements-and-axioms.txt#L404) |
| lemma | [`MP.split_factor`](../MP/Distribution.lean#L34) | [Audit](../Audit.lean#L164) | [Axioms](evidence/statements-and-axioms.txt#L405) |
| lemma | [`MP.heat_recip`](../MP/Distribution.lean#L38) | [Audit](../Audit.lean#L165) | [Axioms](evidence/statements-and-axioms.txt#L406) |
| lemma | [`MP.split_heat`](../MP/Distribution.lean#L50) | [Audit](../Audit.lean#L166) | [Axioms](evidence/statements-and-axioms.txt#L407) |
| def | [`MP.Allowed`](../MP/Distribution.lean#L55) | — | — |
| def | [`MP.CanPass`](../MP/Distribution.lean#L58) | — | — |
| def | [`MP.CanFail`](../MP/Distribution.lean#L61) | — | — |
| theorem | [`MP.Allowed.outer`](../MP/Distribution.lean#L64) | [Audit](../Audit.lean#L167) | [Axioms](evidence/statements-and-axioms.txt#L408) |
| theorem | [`MP.single_allowed`](../MP/Distribution.lean#L67) | [Audit](../Audit.lean#L168) | [Axioms](evidence/statements-and-axioms.txt#L409) |
| theorem | [`MP.canFail_iff`](../MP/Distribution.lean#L75) | [Audit](../Audit.lean#L169) | [Axioms](evidence/statements-and-axioms.txt#L410) |
| theorem | [`MP.odd_pass`](../MP/Distribution.lean#L87) | [Audit](../Audit.lean#L170) | [Axioms](evidence/statements-and-axioms.txt#L411) |
| theorem | [`MP.even_product_lt`](../MP/Distribution.lean#L112) | [Audit](../Audit.lean#L171) | [Axioms](evidence/statements-and-axioms.txt#L412) |
| lemma | [`MP.split_approach`](../MP/Distribution.lean#L128) | [Audit](../Audit.lean#L172) | [Axioms](evidence/statements-and-axioms.txt#L413) |
| theorem | [`MP.even_pass_iff`](../MP/Distribution.lean#L153) | [Audit](../Audit.lean#L173) | [Axioms](evidence/statements-and-axioms.txt#L414) |

## Endpoints

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| lemma | [`MP.Spectrum.smaller_of_slack`](../MP/Endpoints.lean#L17) | [Audit](../Audit.lean#L176) | [Axioms](evidence/statements-and-axioms.txt#L415) |
| theorem | [`MP.Spectrum.least_radius_iff`](../MP/Endpoints.lean#L54) | [Audit](../Audit.lean#L177) | [Axioms](evidence/statements-and-axioms.txt#L416) |
| def | [`MP.Spectrum.atRadius`](../MP/Endpoints.lean#L89) | — | — |
| lemma | [`MP.Spectrum.radius_atRadius`](../MP/Endpoints.lean#L92) | [Audit](../Audit.lean#L178) | [Axioms](evidence/statements-and-axioms.txt#L417) |
| theorem | [`MP.Spectrum.greatest_volume`](../MP/Endpoints.lean#L99) | [Audit](../Audit.lean#L179) | [Axioms](evidence/statements-and-axioms.txt#L418) |
| theorem | [`MP.Spectrum.least_volume_iff`](../MP/Endpoints.lean#L114) | [Audit](../Audit.lean#L180) | [Axioms](evidence/statements-and-axioms.txt#L419) |

## Entropy

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| lemma | [`MP.violation_large`](../MP/Entropy.lean#L19) | [Audit](../Audit.lean#L183) | [Axioms](evidence/statements-and-axioms.txt#L420) |
| theorem | [`MP.IsCut.large_axis_of_le`](../MP/Entropy.lean#L30) | [Audit](../Audit.lean#L184) | [Axioms](evidence/statements-and-axioms.txt#L421) |
| def | [`MP.planeAlong`](../MP/Entropy.lean#L55) | — | — |
| lemma | [`MP.plane_initial`](../MP/Entropy.lean#L58) | [Audit](../Audit.lean#L185) | [Axioms](evidence/statements-and-axioms.txt#L422) |
| lemma | [`MP.plane_deriv`](../MP/Entropy.lean#L61) | [Audit](../Audit.lean#L186) | [Axioms](evidence/statements-and-axioms.txt#L423) |
| lemma | [`MP.plane_contact`](../MP/Entropy.lean#L70) | [Audit](../Audit.lean#L187) | [Axioms](evidence/statements-and-axioms.txt#L424) |
| lemma | [`MP.no_contact`](../MP/Entropy.lean#L87) | [Audit](../Audit.lean#L188) | [Axioms](evidence/statements-and-axioms.txt#L425) |
| lemma | [`MP.score_tilt`](../MP/Entropy.lean#L111) | [Audit](../Audit.lean#L189) | [Axioms](evidence/statements-and-axioms.txt#L426) |
| theorem | [`MP.no_local_support_of_axis`](../MP/Entropy.lean#L120) | [Audit](../Audit.lean#L190) | [Axioms](evidence/statements-and-axioms.txt#L427) |
| theorem | [`MP.no_local_support`](../MP/Entropy.lean#L150) | [Audit](../Audit.lean#L191) | [Axioms](evidence/statements-and-axioms.txt#L428) |
| theorem | [`MP.no_local_support_of_le`](../MP/Entropy.lean#L162) | [Audit](../Audit.lean#L192) | [Axioms](evidence/statements-and-axioms.txt#L429) |

## Floor

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| lemma | [`MP.Spectrum.atRadius_zero`](../MP/Floor.lean#L17) | [Audit](../Audit.lean#L195) | [Axioms](evidence/statements-and-axioms.txt#L430) |
| lemma | [`MP.Spectrum.atRadius_strict`](../MP/Floor.lean#L23) | [Audit](../Audit.lean#L196) | [Axioms](evidence/statements-and-axioms.txt#L431) |
| theorem | [`MP.Spectrum.angular_floor_lt`](../MP/Floor.lean#L30) | [Audit](../Audit.lean#L197) | [Axioms](evidence/statements-and-axioms.txt#L432) |
| lemma | [`MP.Spectrum.glb_iff_near`](../MP/Floor.lean#L39) | [Audit](../Audit.lean#L198) | [Axioms](evidence/statements-and-axioms.txt#L433) |
| lemma | [`MP.Spectrum.norm_threshold`](../MP/Floor.lean#L67) | [Audit](../Audit.lean#L199) | [Axioms](evidence/statements-and-axioms.txt#L434) |
| theorem | [`MP.Spectrum.angular_floor_iff`](../MP/Floor.lean#L84) | [Audit](../Audit.lean#L200) | [Axioms](evidence/statements-and-axioms.txt#L435) |

## Horizon

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.heat`](../MP/Horizon.lean#L16) | — | — |
| def | [`MP.otherMass`](../MP/Horizon.lean#L19) | — | — |
| def | [`MP.Outer`](../MP/Horizon.lean#L22) | — | — |
| lemma | [`MP.log_weighted`](../MP/Horizon.lean#L25) | [Audit](../Audit.lean#L203) | [Axioms](evidence/statements-and-axioms.txt#L436) |
| theorem | [`MP.outer_of_heat`](../MP/Horizon.lean#L41) | [Audit](../Audit.lean#L204) | [Axioms](evidence/statements-and-axioms.txt#L437) |
| lemma | [`MP.heat_antitone`](../MP/Horizon.lean#L59) | [Audit](../Audit.lean#L205) | [Axioms](evidence/statements-and-axioms.txt#L438) |
| theorem | [`MP.heat_of_few_spins`](../MP/Horizon.lean#L70) | [Audit](../Audit.lean#L206) | [Axioms](evidence/statements-and-axioms.txt#L439) |

## Interval

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Spectrum.axisMass`](../MP/Interval.lean#L18) | — | — |
| lemma | [`MP.Spectrum.axisMass_mono`](../MP/Interval.lean#L20) | [Audit](../Audit.lean#L209) | [Axioms](evidence/statements-and-axioms.txt#L440) |
| lemma | [`MP.Spectrum.axisMass_formula`](../MP/Interval.lean#L26) | [Audit](../Audit.lean#L210) | [Axioms](evidence/statements-and-axioms.txt#L441) |
| lemma | [`MP.Spectrum.fits_lower`](../MP/Interval.lean#L33) | [Audit](../Audit.lean#L211) | [Axioms](evidence/statements-and-axioms.txt#L442) |
| lemma | [`MP.Spectrum.dilute`](../MP/Interval.lean#L39) | [Audit](../Audit.lean#L212) | [Axioms](evidence/statements-and-axioms.txt#L443) |
| theorem | [`MP.Spectrum.fits_upward`](../MP/Interval.lean#L63) | [Audit](../Audit.lean#L213) | [Axioms](evidence/statements-and-axioms.txt#L444) |
| theorem | [`MP.Spectrum.radius_interval`](../MP/Interval.lean#L74) | [Audit](../Audit.lean#L214) | [Axioms](evidence/statements-and-axioms.txt#L445) |
| theorem | [`MP.Spectrum.greatest_radius`](../MP/Interval.lean#L81) | [Audit](../Audit.lean#L215) | [Axioms](evidence/statements-and-axioms.txt#L446) |
| lemma | [`MP.Spectrum.radiusSq_mono`](../MP/Interval.lean#L111) | [Audit](../Audit.lean#L216) | [Axioms](evidence/statements-and-axioms.txt#L447) |
| theorem | [`MP.Spectrum.volume_interval`](../MP/Interval.lean#L123) | [Audit](../Audit.lean#L217) | [Axioms](evidence/statements-and-axioms.txt#L448) |

## Inverse

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Spectrum.normSq`](../MP/Inverse.lean#L19) | — | — |
| def | [`MP.Spectrum.radiusSq`](../MP/Inverse.lean#L21) | — | — |
| def | [`MP.Spectrum.Fits`](../MP/Inverse.lean#L24) | — | — |
| def | [`MP.Spectrum.AtVolume`](../MP/Inverse.lean#L29) | — | — |
| lemma | [`MP.Spectrum.norm_total`](../MP/Inverse.lean#L36) | [Audit](../Audit.lean#L220) | [Axioms](evidence/statements-and-axioms.txt#L449) |
| lemma | [`MP.Spectrum.response_radius`](../MP/Inverse.lean#L43) | [Audit](../Audit.lean#L221) | [Axioms](evidence/statements-and-axioms.txt#L450) |
| theorem | [`MP.Spectrum.atVolume_iff_fits`](../MP/Inverse.lean#L54) | [Audit](../Audit.lean#L222) | [Axioms](evidence/statements-and-axioms.txt#L451) |
| lemma | [`MP.Spectrum.inverse_radius`](../MP/Inverse.lean#L85) | [Audit](../Audit.lean#L223) | [Axioms](evidence/statements-and-axioms.txt#L452) |
| theorem | [`MP.Spectrum.volume_iff`](../MP/Inverse.lean#L98) | [Audit](../Audit.lean#L224) | [Axioms](evidence/statements-and-axioms.txt#L453) |

## Isentrope

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Adiabatic.disc`](../MP/Isentrope.lean#L20) | — | — |
| def | [`MP.Adiabatic.y`](../MP/Isentrope.lean#L21) | — | — |
| def | [`MP.Adiabatic.charge`](../MP/Isentrope.lean#L22) | — | — |
| def | [`MP.Adiabatic.cell`](../MP/Isentrope.lean#L23) | — | — |
| def | [`MP.Adiabatic.adjust`](../MP/Isentrope.lean#L24) | — | — |
| lemma | [`MP.Adiabatic.disc_zero`](../MP/Isentrope.lean#L26) | [Audit](../Audit.lean#L227) | [Axioms](evidence/statements-and-axioms.txt#L454) |
| lemma | [`MP.Adiabatic.y_zero`](../MP/Isentrope.lean#L27) | [Audit](../Audit.lean#L228) | [Axioms](evidence/statements-and-axioms.txt#L455) |
| lemma | [`MP.Adiabatic.adjust_zero`](../MP/Isentrope.lean#L31) | [Audit](../Audit.lean#L229) | [Axioms](evidence/statements-and-axioms.txt#L456) |
| lemma | [`MP.Adiabatic.y_deriv`](../MP/Isentrope.lean#L35) | [Audit](../Audit.lean#L230) | [Axioms](evidence/statements-and-axioms.txt#L457) |
| lemma | [`MP.Adiabatic.adjust_deriv`](../MP/Isentrope.lean#L51) | [Audit](../Audit.lean#L231) | [Axioms](evidence/statements-and-axioms.txt#L458) |
| lemma | [`MP.Adiabatic.charge_eventually`](../MP/Isentrope.lean#L60) | [Audit](../Audit.lean#L232) | [Axioms](evidence/statements-and-axioms.txt#L459) |
| def | [`MP.Adiabatic.rPath`](../MP/Isentrope.lean#L88) | — | — |
| def | [`MP.Adiabatic.adsArea`](../MP/Isentrope.lean#L91) | — | — |
| def | [`MP.Adiabatic.adsMass`](../MP/Isentrope.lean#L94) | — | — |
| def | [`MP.Adiabatic.massPath`](../MP/Isentrope.lean#L98) | — | — |
| def | [`MP.Adiabatic.lambdaPath`](../MP/Isentrope.lean#L101) | — | — |
| lemma | [`MP.Adiabatic.rPath_zero`](../MP/Isentrope.lean#L103) | [Audit](../Audit.lean#L233) | [Axioms](evidence/statements-and-axioms.txt#L460) |
| lemma | [`MP.Adiabatic.adjust_prod_deriv`](../MP/Isentrope.lean#L107) | [Audit](../Audit.lean#L234) | [Axioms](evidence/statements-and-axioms.txt#L461) |
| lemma | [`MP.Adiabatic.rPath_deriv`](../MP/Isentrope.lean#L114) | [Audit](../Audit.lean#L235) | [Axioms](evidence/statements-and-axioms.txt#L462) |
| lemma | [`MP.Adiabatic.lambda_deriv`](../MP/Isentrope.lean#L123) | [Audit](../Audit.lean#L236) | [Axioms](evidence/statements-and-axioms.txt#L463) |
| lemma | [`MP.Adiabatic.fixed_charges`](../MP/Isentrope.lean#L132) | [Audit](../Audit.lean#L237) | [Axioms](evidence/statements-and-axioms.txt#L464) |

## Limit

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Spectrum.NearZero`](../MP/Limit.lean#L17) | — | — |
| lemma | [`MP.Spectrum.near_event`](../MP/Limit.lean#L20) | [Audit](../Audit.lean#L240) | [Axioms](evidence/statements-and-axioms.txt#L465) |
| lemma | [`MP.Spectrum.nonzero_norm`](../MP/Limit.lean#L27) | [Audit](../Audit.lean#L241) | [Axioms](evidence/statements-and-axioms.txt#L466) |
| def | [`MP.Spectrum.tail`](../MP/Limit.lean#L39) | — | — |
| lemma | [`MP.Spectrum.tail_bound`](../MP/Limit.lean#L44) | [Audit](../Audit.lean#L242) | [Axioms](evidence/statements-and-axioms.txt#L467) |
| lemma | [`MP.Spectrum.near_necessary`](../MP/Limit.lean#L104) | [Audit](../Audit.lean#L243) | [Axioms](evidence/statements-and-axioms.txt#L468) |
| lemma | [`MP.Spectrum.odd_fit`](../MP/Limit.lean#L137) | [Audit](../Audit.lean#L244) | [Axioms](evidence/statements-and-axioms.txt#L469) |
| theorem | [`MP.Spectrum.near_zero_iff`](../MP/Limit.lean#L162) | [Audit](../Audit.lean#L245) | [Axioms](evidence/statements-and-axioms.txt#L470) |

## Means

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Means.gap`](../MP/Means.lean#L18) | — | — |
| def | [`MP.Means.slope`](../MP/Means.lean#L19) | — | — |
| lemma | [`MP.Means.gap_deriv`](../MP/Means.lean#L21) | [Audit](../Audit.lean#L248) | [Axioms](evidence/statements-and-axioms.txt#L471) |
| lemma | [`MP.Means.gap_cont`](../MP/Means.lean#L31) | [Audit](../Audit.lean#L249) | [Axioms](evidence/statements-and-axioms.txt#L472) |
| lemma | [`MP.Means.support`](../MP/Means.lean#L34) | [Audit](../Audit.lean#L250) | [Axioms](evidence/statements-and-axioms.txt#L473) |
| lemma | [`MP.Means.drop_small`](../MP/Means.lean#L95) | [Audit](../Audit.lean#L251) | [Axioms](evidence/statements-and-axioms.txt#L474) |
| theorem | [`MP.Means.normalized_upper`](../MP/Means.lean#L104) | [Audit](../Audit.lean#L252) | [Axioms](evidence/statements-and-axioms.txt#L475) |
| theorem | [`MP.Means.product_upper`](../MP/Means.lean#L138) | [Audit](../Audit.lean#L253) | [Axioms](evidence/statements-and-axioms.txt#L476) |

## Phase

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| theorem | [`MP.Even.even_small_pass`](../MP/Phase.lean#L19) | [Audit](../Audit.lean#L256) | [Axioms](evidence/statements-and-axioms.txt#L477) |
| theorem | [`MP.Even.canPass_iff`](../MP/Phase.lean#L47) | [Audit](../Audit.lean#L257) | [Axioms](evidence/statements-and-axioms.txt#L478) |
| lemma | [`MP.Even.cap_strict`](../MP/Phase.lean#L56) | [Audit](../Audit.lean#L258) | [Axioms](evidence/statements-and-axioms.txt#L479) |
| lemma | [`MP.Even.distinct_cuts`](../MP/Phase.lean#L66) | [Audit](../Audit.lean#L259) | [Axioms](evidence/statements-and-axioms.txt#L480) |
| theorem | [`MP.Even.six_upper_bounds`](../MP/Phase.lean#L78) | [Audit](../Audit.lean#L260) | [Axioms](evidence/statements-and-axioms.txt#L481) |
| theorem | [`MP.odd_phase`](../MP/Phase.lean#L102) | [Audit](../Audit.lean#L261) | [Axioms](evidence/statements-and-axioms.txt#L482) |
| theorem | [`MP.even_phase`](../MP/Phase.lean#L110) | [Audit](../Audit.lean#L262) | [Axioms](evidence/statements-and-axioms.txt#L483) |
| theorem | [`MP.six_phase`](../MP/Phase.lean#L121) | [Audit](../Audit.lean#L263) | [Axioms](evidence/statements-and-axioms.txt#L484) |

## Physical

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Physical.reducedMass`](../MP/Physical.lean#L19) | — | — |
| def | [`MP.Physical.index`](../MP/Physical.lean#L20) | — | — |
| def | [`MP.Physical.relation`](../MP/Physical.lean#L24) | — | — |
| def | [`MP.Physical.Response`](../MP/Physical.lean#L30) | — | — |
| def | [`MP.Physical.Attains`](../MP/Physical.lean#L41) | — | — |
| lemma | [`MP.Physical.radius_order`](../MP/Physical.lean#L49) | [Audit](../Audit.lean#L266) | [Axioms](evidence/statements-and-axioms.txt#L485) |
| lemma | [`MP.Physical.reduced_mass_iff`](../MP/Physical.lean#L68) | [Audit](../Audit.lean#L267) | [Axioms](evidence/statements-and-axioms.txt#L486) |
| lemma | [`MP.Physical.norm_iff`](../MP/Physical.lean#L76) | [Audit](../Audit.lean#L268) | [Axioms](evidence/statements-and-axioms.txt#L487) |
| lemma | [`MP.Physical.response_iff`](../MP/Physical.lean#L85) | [Audit](../Audit.lean#L269) | [Axioms](evidence/statements-and-axioms.txt#L488) |
| theorem | [`MP.Physical.attainable_iff`](../MP/Physical.lean#L92) | [Audit](../Audit.lean#L270) | [Axioms](evidence/statements-and-axioms.txt#L489) |
| theorem | [`MP.Physical.classification`](../MP/Physical.lean#L141) | [Audit](../Audit.lean#L271) | [Axioms](evidence/statements-and-axioms.txt#L490) |

## Range

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Spectrum.offset`](../MP/Range.lean#L17) | — | — |
| def | [`MP.Spectrum.excess`](../MP/Range.lean#L18) | — | — |
| def | [`MP.Spectrum.stretch`](../MP/Range.lean#L20) | — | — |
| def | [`MP.Spectrum.big`](../MP/Range.lean#L24) | — | — |
| def | [`MP.Spectrum.small`](../MP/Range.lean#L25) | — | — |
| def | [`MP.Spectrum.Test`](../MP/Range.lean#L28) | — | — |
| lemma | [`MP.Spectrum.offset_bounds`](../MP/Range.lean#L33) | [Audit](../Audit.lean#L274) | [Axioms](evidence/statements-and-axioms.txt#L491) |
| lemma | [`MP.Spectrum.stretch_eq`](../MP/Range.lean#L38) | [Audit](../Audit.lean#L275) | [Axioms](evidence/statements-and-axioms.txt#L492) |
| lemma | [`MP.Spectrum.edge_data`](../MP/Range.lean#L51) | [Audit](../Audit.lean#L276) | [Axioms](evidence/statements-and-axioms.txt#L493) |
| lemma | [`MP.Spectrum.balanced`](../MP/Range.lean#L76) | [Audit](../Audit.lean#L277) | [Axioms](evidence/statements-and-axioms.txt#L494) |
| lemma | [`MP.Spectrum.interpolate`](../MP/Range.lean#L97) | [Audit](../Audit.lean#L278) | [Axioms](evidence/statements-and-axioms.txt#L495) |
| theorem | [`MP.Spectrum.product_iff`](../MP/Range.lean#L105) | [Audit](../Audit.lean#L279) | [Axioms](evidence/statements-and-axioms.txt#L496) |

## Ratio

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Ratio.Roots`](../MP/Ratio.lean#L18) | — | — |
| def | [`MP.Ratio.curve`](../MP/Ratio.lean#L21) | — | — |
| def | [`MP.Ratio.peak`](../MP/Ratio.lean#L22) | — | — |
| lemma | [`MP.Ratio.peak_bounds`](../MP/Ratio.lean#L24) | [Audit](../Audit.lean#L282) | [Axioms](evidence/statements-and-axioms.txt#L497) |
| lemma | [`MP.Ratio.peak_sq`](../MP/Ratio.lean#L30) | [Audit](../Audit.lean#L283) | [Axioms](evidence/statements-and-axioms.txt#L498) |
| lemma | [`MP.Ratio.peak_value`](../MP/Ratio.lean#L34) | [Audit](../Audit.lean#L284) | [Axioms](evidence/statements-and-axioms.txt#L499) |
| lemma | [`MP.Ratio.curve_deriv`](../MP/Ratio.lean#L43) | [Audit](../Audit.lean#L285) | [Axioms](evidence/statements-and-axioms.txt#L500) |
| lemma | [`MP.Ratio.curve_cont`](../MP/Ratio.lean#L58) | [Audit](../Audit.lean#L286) | [Axioms](evidence/statements-and-axioms.txt#L501) |
| lemma | [`MP.Ratio.rising`](../MP/Ratio.lean#L61) | [Audit](../Audit.lean#L287) | [Axioms](evidence/statements-and-axioms.txt#L502) |
| lemma | [`MP.Ratio.falling`](../MP/Ratio.lean#L72) | [Audit](../Audit.lean#L288) | [Axioms](evidence/statements-and-axioms.txt#L503) |
| lemma | [`MP.Ratio.two_curve_iff`](../MP/Ratio.lean#L89) | [Audit](../Audit.lean#L289) | [Axioms](evidence/statements-and-axioms.txt#L504) |
| lemma | [`MP.Ratio.endpoint_cut`](../MP/Ratio.lean#L117) | [Audit](../Audit.lean#L290) | [Axioms](evidence/statements-and-axioms.txt#L505) |
| lemma | [`MP.Ratio.equality_heat`](../MP/Ratio.lean#L134) | [Audit](../Audit.lean#L291) | [Axioms](evidence/statements-and-axioms.txt#L506) |
| def | [`MP.Ratio.load`](../MP/Ratio.lean#L142) | — | — |
| def | [`MP.Ratio.point`](../MP/Ratio.lean#L143) | — | — |
| lemma | [`MP.Ratio.load_mono`](../MP/Ratio.lean#L145) | [Audit](../Audit.lean#L292) | [Axioms](evidence/statements-and-axioms.txt#L507) |
| lemma | [`MP.Ratio.load_pos`](../MP/Ratio.lean#L151) | [Audit](../Audit.lean#L293) | [Axioms](evidence/statements-and-axioms.txt#L508) |
| lemma | [`MP.Ratio.point_spec`](../MP/Ratio.lean#L155) | [Audit](../Audit.lean#L294) | [Axioms](evidence/statements-and-axioms.txt#L509) |
| lemma | [`MP.Ratio.parametrize`](../MP/Ratio.lean#L161) | [Audit](../Audit.lean#L295) | [Axioms](evidence/statements-and-axioms.txt#L510) |
| lemma | [`MP.Ratio.endpoint_value`](../MP/Ratio.lean#L181) | [Audit](../Audit.lean#L296) | [Axioms](evidence/statements-and-axioms.txt#L511) |
| lemma | [`MP.Ratio.roots_iff`](../MP/Ratio.lean#L189) | [Audit](../Audit.lean#L297) | [Axioms](evidence/statements-and-axioms.txt#L512) |
| lemma | [`MP.Ratio.peak_before`](../MP/Ratio.lean#L204) | [Audit](../Audit.lean#L298) | [Axioms](evidence/statements-and-axioms.txt#L513) |
| theorem | [`MP.Ratio.two_positive_iff`](../MP/Ratio.lean#L218) | [Audit](../Audit.lean#L299) | [Axioms](evidence/statements-and-axioms.txt#L514) |
| def | [`MP.Ratio.RayTie`](../MP/Ratio.lean#L239) | — | — |
| lemma | [`MP.Ratio.radius_eq`](../MP/Ratio.lean#L244) | [Audit](../Audit.lean#L300) | [Axioms](evidence/statements-and-axioms.txt#L515) |
| lemma | [`MP.Ratio.rayTie_iff`](../MP/Ratio.lean#L266) | [Audit](../Audit.lean#L301) | [Axioms](evidence/statements-and-axioms.txt#L516) |
| theorem | [`MP.Ratio.two_outer_iff`](../MP/Ratio.lean#L301) | [Audit](../Audit.lean#L302) | [Axioms](evidence/statements-and-axioms.txt#L517) |

## Ray

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.ray`](../MP/Ray.lean#L19) | — | — |
| def | [`MP.margin`](../MP/Ray.lean#L21) | — | — |
| def | [`MP.G`](../MP/Ray.lean#L24) | — | — |
| def | [`MP.secant`](../MP/Ray.lean#L27) | — | — |
| lemma | [`MP.ray_nonneg`](../MP/Ray.lean#L31) | [Audit](../Audit.lean#L305) | [Axioms](evidence/statements-and-axioms.txt#L518) |
| lemma | [`MP.ray_total`](../MP/Ray.lean#L34) | [Audit](../Audit.lean#L306) | [Axioms](evidence/statements-and-axioms.txt#L519) |
| lemma | [`MP.margin_as_log`](../MP/Ray.lean#L38) | [Audit](../Audit.lean#L307) | [Axioms](evidence/statements-and-axioms.txt#L520) |
| theorem | [`MP.ray_criterion`](../MP/Ray.lean#L45) | [Audit](../Audit.lean#L308) | [Axioms](evidence/statements-and-axioms.txt#L521) |
| lemma | [`MP.margin_zero`](../MP/Ray.lean#L52) | [Audit](../Audit.lean#L309) | [Axioms](evidence/statements-and-axioms.txt#L522) |
| lemma | [`MP.deriv_margin`](../MP/Ray.lean#L55) | [Audit](../Audit.lean#L310) | [Axioms](evidence/statements-and-axioms.txt#L523) |
| lemma | [`MP.secant_identity`](../MP/Ray.lean#L79) | [Audit](../Audit.lean#L311) | [Axioms](evidence/statements-and-axioms.txt#L524) |
| lemma | [`MP.secant_strict`](../MP/Ray.lean#L94) | [Audit](../Audit.lean#L312) | [Axioms](evidence/statements-and-axioms.txt#L525) |
| lemma | [`MP.secant_upper`](../MP/Ray.lean#L122) | [Audit](../Audit.lean#L313) | [Axioms](evidence/statements-and-axioms.txt#L526) |
| lemma | [`MP.margin_mvt`](../MP/Ray.lean#L135) | [Audit](../Audit.lean#L314) | [Axioms](evidence/statements-and-axioms.txt#L527) |
| theorem | [`MP.no_three_crossings`](../MP/Ray.lean#L149) | [Audit](../Audit.lean#L315) | [Axioms](evidence/statements-and-axioms.txt#L528) |
| theorem | [`MP.no_return`](../MP/Ray.lean#L175) | [Audit](../Audit.lean#L316) | [Axioms](evidence/statements-and-axioms.txt#L529) |

## Redistribute

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.concentrate`](../MP/Redistribute.lean#L20) | — | — |
| lemma | [`MP.concentrate_total`](../MP/Redistribute.lean#L23) | [Audit](../Audit.lean#L319) | [Axioms](evidence/statements-and-axioms.txt#L530) |
| lemma | [`MP.concentrate_zero`](../MP/Redistribute.lean#L28) | [Audit](../Audit.lean#L320) | [Axioms](evidence/statements-and-axioms.txt#L531) |
| lemma | [`MP.concentrate_one`](../MP/Redistribute.lean#L32) | [Audit](../Audit.lean#L321) | [Axioms](evidence/statements-and-axioms.txt#L532) |
| lemma | [`MP.concentrate_nonneg`](../MP/Redistribute.lean#L36) | [Audit](../Audit.lean#L322) | [Axioms](evidence/statements-and-axioms.txt#L533) |
| lemma | [`MP.heat_compare`](../MP/Redistribute.lean#L44) | [Audit](../Audit.lean#L323) | [Axioms](evidence/statements-and-axioms.txt#L534) |
| lemma | [`MP.concentrate_warm`](../MP/Redistribute.lean#L69) | [Audit](../Audit.lean#L324) | [Axioms](evidence/statements-and-axioms.txt#L535) |
| theorem | [`MP.Allowed.between`](../MP/Redistribute.lean#L78) | [Audit](../Audit.lean#L325) | [Axioms](evidence/statements-and-axioms.txt#L536) |
| theorem | [`MP.pass_on_boundary`](../MP/Redistribute.lean#L102) | [Audit](../Audit.lean#L326) | [Axioms](evidence/statements-and-axioms.txt#L537) |

## Reentry

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| lemma | [`MP.margin_cont`](../MP/Reentry.lean#L16) | [Audit](../Audit.lean#L329) | [Axioms](evidence/statements-and-axioms.txt#L538) |
| lemma | [`MP.ray_strict`](../MP/Reentry.lean#L20) | [Audit](../Audit.lean#L330) | [Axioms](evidence/statements-and-axioms.txt#L539) |
| lemma | [`MP.ray_weak`](../MP/Reentry.lean#L25) | [Audit](../Audit.lean#L331) | [Axioms](evidence/statements-and-axioms.txt#L540) |
| theorem | [`MP.two_crossing_chart`](../MP/Reentry.lean#L31) | [Audit](../Audit.lean#L332) | [Axioms](evidence/statements-and-axioms.txt#L541) |
| def | [`MP.demoU`](../MP/Reentry.lean#L65) | — | — |
| lemma | [`MP.demoU_pos`](../MP/Reentry.lean#L67) | [Audit](../Audit.lean#L333) | [Axioms](evidence/statements-and-axioms.txt#L542) |
| lemma | [`MP.demoU_sum`](../MP/Reentry.lean#L68) | [Audit](../Audit.lean#L334) | [Axioms](evidence/statements-and-axioms.txt#L543) |
| theorem | [`MP.demo_physical`](../MP/Reentry.lean#L70) | [Audit](../Audit.lean#L335) | [Axioms](evidence/statements-and-axioms.txt#L544) |
| theorem | [`MP.three_tests`](../MP/Reentry.lean#L79) | [Audit](../Audit.lean#L336) | [Axioms](evidence/statements-and-axioms.txt#L545) |
| theorem | [`MP.physical_reentry`](../MP/Reentry.lean#L89) | [Audit](../Audit.lean#L337) | [Axioms](evidence/statements-and-axioms.txt#L546) |

## Result

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.spins6`](../MP/Result.lean#L21) | — | — |
| lemma | [`MP.spins6_values`](../MP/Result.lean#L23) | [Audit](../Audit.lean#L340) | [Axioms](evidence/statements-and-axioms.txt#L547) |
| theorem | [`MP.physical_counterexample`](../MP/Result.lean#L29) | [Audit](../Audit.lean#L341) | [Axioms](evidence/statements-and-axioms.txt#L548) |

## Signs

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Angular.Tight`](../MP/Signs.lean#L13) | — | — |
| def | [`MP.Angular.Strict`](../MP/Signs.lean#L17) | — | — |
| lemma | [`MP.Angular.at_equality`](../MP/Signs.lean#L21) | [Audit](../Audit.lean#L344) | [Axioms](evidence/statements-and-axioms.txt#L549) |
| lemma | [`MP.Angular.equality_position`](../MP/Signs.lean#L27) | [Audit](../Audit.lean#L345) | [Axioms](evidence/statements-and-axioms.txt#L550) |
| lemma | [`MP.Angular.pass_downward`](../MP/Signs.lean#L41) | [Audit](../Audit.lean#L346) | [Axioms](evidence/statements-and-axioms.txt#L551) |
| lemma | [`MP.Angular.axis_tight`](../MP/Signs.lean#L48) | [Audit](../Audit.lean#L347) | [Axioms](evidence/statements-and-axioms.txt#L552) |
| theorem | [`MP.Angular.tight_iff`](../MP/Signs.lean#L55) | [Audit](../Audit.lean#L348) | [Axioms](evidence/statements-and-axioms.txt#L553) |
| lemma | [`MP.Angular.strict_from_tight`](../MP/Signs.lean#L87) | [Audit](../Audit.lean#L349) | [Axioms](evidence/statements-and-axioms.txt#L554) |
| theorem | [`MP.Angular.strict_iff`](../MP/Signs.lean#L133) | [Audit](../Audit.lean#L350) | [Axioms](evidence/statements-and-axioms.txt#L555) |

## Six

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| theorem | [`MP.Allowed.realize`](../MP/Six.lean#L15) | [Audit](../Audit.lean#L353) | [Axioms](evidence/statements-and-axioms.txt#L556) |
| theorem | [`MP.six_two_axes`](../MP/Six.lean#L36) | [Audit](../Audit.lean#L354) | [Axioms](evidence/statements-and-axioms.txt#L557) |
| lemma | [`MP.six_cubic`](../MP/Six.lean#L55) | [Audit](../Audit.lean#L355) | [Axioms](evidence/statements-and-axioms.txt#L558) |
| theorem | [`MP.six_cubic_unique`](../MP/Six.lean#L76) | [Audit](../Audit.lean#L356) | [Axioms](evidence/statements-and-axioms.txt#L559) |
| theorem | [`MP.six_exact`](../MP/Six.lean#L94) | [Audit](../Audit.lean#L357) | [Axioms](evidence/statements-and-axioms.txt#L560) |

## Strict

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| lemma | [`MP.heat_continuous`](../MP/Strict.lean#L14) | [Audit](../Audit.lean#L360) | [Axioms](evidence/statements-and-axioms.txt#L561) |
| def | [`MP.mix`](../MP/Strict.lean#L30) | — | — |
| lemma | [`MP.gain_mix`](../MP/Strict.lean#L32) | [Audit](../Audit.lean#L361) | [Axioms](evidence/statements-and-axioms.txt#L562) |
| theorem | [`MP.strict_total`](../MP/Strict.lean#L60) | [Audit](../Audit.lean#L362) | [Axioms](evidence/statements-and-axioms.txt#L563) |

## Threshold

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.profile`](../MP/Threshold.lean#L13) | — | — |
| def | [`MP.turn`](../MP/Threshold.lean#L16) | — | — |
| lemma | [`MP.turn_pos`](../MP/Threshold.lean#L18) | [Audit](../Audit.lean#L365) | [Axioms](evidence/statements-and-axioms.txt#L564) |
| lemma | [`MP.profile_iff`](../MP/Threshold.lean#L23) | [Audit](../Audit.lean#L366) | [Axioms](evidence/statements-and-axioms.txt#L565) |
| lemma | [`MP.profile_zero_iff`](../MP/Threshold.lean#L31) | [Audit](../Audit.lean#L367) | [Axioms](evidence/statements-and-axioms.txt#L566) |
| lemma | [`MP.profile_origin`](../MP/Threshold.lean#L42) | [Audit](../Audit.lean#L368) | [Axioms](evidence/statements-and-axioms.txt#L567) |
| lemma | [`MP.slope_profile`](../MP/Threshold.lean#L45) | [Audit](../Audit.lean#L369) | [Axioms](evidence/statements-and-axioms.txt#L568) |
| lemma | [`MP.cont_profile`](../MP/Threshold.lean#L61) | [Audit](../Audit.lean#L370) | [Axioms](evidence/statements-and-axioms.txt#L569) |
| lemma | [`MP.profile_up`](../MP/Threshold.lean#L65) | [Audit](../Audit.lean#L371) | [Axioms](evidence/statements-and-axioms.txt#L570) |
| lemma | [`MP.profile_down`](../MP/Threshold.lean#L76) | [Audit](../Audit.lean#L372) | [Axioms](evidence/statements-and-axioms.txt#L571) |
| lemma | [`MP.profile_negative_far`](../MP/Threshold.lean#L90) | [Audit](../Audit.lean#L373) | [Axioms](evidence/statements-and-axioms.txt#L572) |
| theorem | [`MP.low_dim`](../MP/Threshold.lean#L112) | [Audit](../Audit.lean#L374) | [Axioms](evidence/statements-and-axioms.txt#L573) |
| structure | [`MP.IsCut`](../MP/Threshold.lean#L117) | — | — |
| theorem | [`MP.exists_cut`](../MP/Threshold.lean#L123) | [Audit](../Audit.lean#L375) | [Axioms](evidence/statements-and-axioms.txt#L574) |
| theorem | [`MP.IsCut.criterion`](../MP/Threshold.lean#L144) | [Audit](../Audit.lean#L376) | [Axioms](evidence/statements-and-axioms.txt#L575) |
| theorem | [`MP.IsCut.equality`](../MP/Threshold.lean#L157) | [Audit](../Audit.lean#L377) | [Axioms](evidence/statements-and-axioms.txt#L576) |
| theorem | [`MP.unique_positive_cut`](../MP/Threshold.lean#L163) | [Audit](../Audit.lean#L378) | [Axioms](evidence/statements-and-axioms.txt#L577) |

## Triple

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.SixState`](../MP/Triple.lean#L15) | — | — |
| lemma | [`MP.six_radius_identities`](../MP/Triple.lean#L19) | [Audit](../Audit.lean#L381) | [Axioms](evidence/statements-and-axioms.txt#L578) |
| lemma | [`MP.six_axes_exist`](../MP/Triple.lean#L47) | [Audit](../Audit.lean#L382) | [Axioms](evidence/statements-and-axioms.txt#L579) |
| theorem | [`MP.six_radius_iff`](../MP/Triple.lean#L68) | [Audit](../Audit.lean#L383) | [Axioms](evidence/statements-and-axioms.txt#L580) |
| def | [`MP.SixSample`](../MP/Triple.lean#L101) | — | — |
| lemma | [`MP.six_sample_of`](../MP/Triple.lean#L107) | [Audit](../Audit.lean#L384) | [Axioms](evidence/statements-and-axioms.txt#L581) |
| theorem | [`MP.three_signs_six`](../MP/Triple.lean#L125) | [Audit](../Audit.lean#L385) | [Axioms](evidence/statements-and-axioms.txt#L582) |

## Twins

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.spinVector`](../MP/Twins.lean#L14) | — | — |
| lemma | [`MP.spin_norm`](../MP/Twins.lean#L16) | [Audit](../Audit.lean#L388) | [Axioms](evidence/statements-and-axioms.txt#L583) |
| theorem | [`MP.volume_by_norm`](../MP/Twins.lean#L24) | [Audit](../Audit.lean#L389) | [Axioms](evidence/statements-and-axioms.txt#L584) |
| def | [`MP.firstA`](../MP/Twins.lean#L34) | — | — |
| def | [`MP.secondA`](../MP/Twins.lean#L35) | — | — |
| lemma | [`MP.first_values`](../MP/Twins.lean#L37) | [Audit](../Audit.lean#L390) | [Axioms](evidence/statements-and-axioms.txt#L585) |
| lemma | [`MP.second_values`](../MP/Twins.lean#L43) | [Audit](../Audit.lean#L391) | [Axioms](evidence/statements-and-axioms.txt#L586) |
| theorem | [`MP.equal_mass_pair`](../MP/Twins.lean#L70) | [Audit](../Audit.lean#L392) | [Axioms](evidence/statements-and-axioms.txt#L587) |

## UnitSlice

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| theorem | [`MP.six_unit_slice`](../MP/UnitSlice.lean#L14) | [Audit](../Audit.lean#L395) | [Axioms](evidence/statements-and-axioms.txt#L588) |
| theorem | [`MP.six_unit_order`](../MP/UnitSlice.lean#L32) | [Audit](../Audit.lean#L396) | [Axioms](evidence/statements-and-axioms.txt#L589) |

## Volume

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.Adiabatic.correct`](../MP/Volume.lean#L18) | — | — |
| lemma | [`MP.Adiabatic.correct_zero`](../MP/Volume.lean#L21) | [Audit](../Audit.lean#L399) | [Axioms](evidence/statements-and-axioms.txt#L590) |
| lemma | [`MP.Adiabatic.correct_deriv`](../MP/Volume.lean#L23) | [Audit](../Audit.lean#L400) | [Axioms](evidence/statements-and-axioms.txt#L591) |
| lemma | [`MP.Adiabatic.mass_path_rewrite`](../MP/Volume.lean#L35) | [Audit](../Audit.lean#L401) | [Axioms](evidence/statements-and-axioms.txt#L592) |
| lemma | [`MP.Adiabatic.mass_path_initial`](../MP/Volume.lean#L52) | [Audit](../Audit.lean#L402) | [Axioms](evidence/statements-and-axioms.txt#L593) |
| lemma | [`MP.Adiabatic.mass_deriv`](../MP/Volume.lean#L59) | [Audit](../Audit.lean#L403) | [Axioms](evidence/statements-and-axioms.txt#L594) |
| lemma | [`MP.Adiabatic.quotient_limit`](../MP/Volume.lean#L74) | [Audit](../Audit.lean#L404) | [Axioms](evidence/statements-and-axioms.txt#L595) |
| def | [`MP.Adiabatic.physicalMass`](../MP/Volume.lean#L84) | — | — |
| def | [`MP.Adiabatic.pressure`](../MP/Volume.lean#L86) | — | — |
| theorem | [`MP.Adiabatic.thermodynamic_volume`](../MP/Volume.lean#L89) | [Audit](../Audit.lean#L405) | [Axioms](evidence/statements-and-axioms.txt#L596) |
| theorem | [`MP.Adiabatic.outer_near_flat`](../MP/Volume.lean#L104) | [Audit](../Audit.lean#L406) | [Axioms](evidence/statements-and-axioms.txt#L597) |

## Witness

| Kind | Declaration | Query | Output |
| --- | --- | --- | --- |
| def | [`MP.spin`](../MP/Witness.lean#L13) | — | — |
| def | [`MP.radial`](../MP/Witness.lean#L16) | — | — |
| def | [`MP.temperature`](../MP/Witness.lean#L17) | — | — |
| theorem | [`MP.single_physical`](../MP/Witness.lean#L21) | [Audit](../Audit.lean#L409) | [Axioms](evidence/statements-and-axioms.txt#L598) |
| theorem | [`MP.six_dimensional_counterexample`](../MP/Witness.lean#L47) | [Audit](../Audit.lean#L410) | [Axioms](evidence/statements-and-axioms.txt#L599) |
| theorem | [`MP.counterexample_in_physical_units`](../MP/Witness.lean#L79) | [Audit](../Audit.lean#L411) | [Axioms](evidence/statements-and-axioms.txt#L600) |
