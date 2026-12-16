# Paper-to-Lean Upper-Layer Proposition Map

This document archives the correspondence between the mathematical results in `paper/fixed_char_dlp.tex` and the Lean 4 (`v4.36.0`) declarations in `prove2me_fixed_char/`.

| Paper Statement | Lean 4 Upper-Layer Declaration | Role in Formal Proof |
|---|---|---|
| Corollary 1.2 ($\forall p \ge 2$, fixed-$p$ DLP $\in \mathsf{P}$) | `FixedPrimeDLP.AllFixedCharacteristicsInP`, `sol_all_fixed_characteristics_in_P` | Capstone $\mathsf{P}$-membership specification (`Spec/FixedPrimeDLPStatement.lean`, pure `Init`) and kernel-checked reduction (`Solutions/Sol_Main_AllFixedCharacteristicsInP.lean`) |
| Zhang (`hexagon:2612.02475v1`, $p = 2$ branch) | `m01_binary_characteristic_in_P` | Characteristic-two $\mathsf{P}$ branch |
| Section 2.2 input/quotient semantics | `m02_algebraic_spec_bridge` | `Valid` $\leftrightarrow$ `MathValid`, `EqMod` bridge, and $\to$ `FieldModel` |
| Section 2.2, Lemma 2.1, Proposition 4.5 | `m03_parameter_schedule_and_lift`, `denominator_cancellation` | Smooth-rough split $M = S_0 L$ and $\bmod\, L^2$ Hensel root $\widehat{u}$ |
| Theorem 4.1, Lemmas 4.2–4.4, Proposition 4.5 | `m04_curve_volcano_and_dual_pullback` | Cyclic floor curve, $2$-volcano split, and dual $2$-isogeny pullback |
| Theorem 5.1, Lemmas 5.2–5.3, Proposition 5.4 | `m05_odd_quartic_circle_secant_table` | Segre quartic circles, $\Delta_{\mathrm{quad}}$ Gram symmetry, rank-one table |
| Theorem 3.1, Lemmas 3.3–3.4 | `m06_odd_kummer_two_round_recovery` | Hasse-shifted Kummer bound ($\le 2\Delta_0 + 10$) & two-round decoder |
| Section 6.1 Pohlig–Hellman & CRT | `m07_smooth_cofactor_group_assembly`, `oddMathSolver_correct` | Arbitrary-base order, least log, and $\bot$ certificate assembly |
| Corollary 1.2 odd-prime ($p \ge 3$) $\mathsf{P}$ branch | `m08_odd_tm0_polynomial_time_realization`, `realize_to_machine` | Fixed-$p$ polynomial-time `TM0` realization and `Init` tape transport |
