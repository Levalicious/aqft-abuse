# aqft-abuse

Formalising the positivity chain behind relative entropy, from the scalar
inequality up toward Araki's definition in algebraic quantum field theory.

## Why

One inequality, `log x ≤ x - 1`, turns out to carry an unreasonable amount:

* classical `D(p‖q) ≥ 0` (Kullback–Leibler),
* Klein's inequality, hence `Tr ρ(log ρ - log σ) ≥ 0` (Umegaki),
* the operator bound `log Δ ≤ Δ - 1`,

and the last is what Araki's relative entropy in QFT rests on.  Witten states
the step in prose:

> one uses the inequality for a non-negative real number `log λ ≤ λ - 1`. This
> inequality for numbers implies the operator inequality `log Δ ≤ Δ - 1`

That "implies" is `cfc_mono`, and here it is machine-checked.

The point of interest is not the inequality but *what needs two arguments*.
Von Neumann entropy of a region in QFT is undefined — local algebras are Type
III₁, with no trace and no density matrices, so the divergence is built into
the algebra rather than being a regulator artifact.  Araki's two-state quantity
survives there and is finite.  In QFT the relative version is not preferred;
it is the only one that exists.

## Status

`AqftAbuse/PositivityChain.lean` — all theorems compile with no `sorry`, and
`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.

| theorem | statement |
| --- | --- |
| `log_le_sub_one` | `0 < x → Real.log x ≤ x - 1` |
| `neg_term_le` | `-(p * log (p / q)) ≤ q - p` for `0 ≤ p`, `0 < q` |
| `kl_nonneg` | `0 ≤ ∑ i, p i * log (p i / q i)` for finite probability vectors |
| `term_ge` | `p - q ≤ p * log (p / q)` |
| `klein_kernel` | `0 ≤ ∑ⱼₖ cⱼₖ · pⱼ log(pⱼ/qₖ)` for doubly stochastic `c` |
| `cfc_log_le_sub_one` | `CFC.log a ≤ a - 1` for self-adjoint `a` with positive spectrum |

`AqftAbuse/Overlap.lean` — unitarity, read twice:

| theorem | statement |
| --- | --- |
| `overlap` | `overlap U j k = ‖U j k‖²` |
| `sum_overlap_row` | `U * Uᴴ = 1 → ∑ₖ overlap U j k = 1` |
| `sum_overlap_col` | `Uᴴ * U = 1 → ∑ⱼ overlap U j k = 1` |
| `overlap_doublyStochastic` | the three hypotheses `klein_kernel` wants |

`AqftAbuse/TraceExpansion.lean` — bookkeeping about diagonals:

| theorem | statement |
| --- | --- |
| `trace_diag_mul_conj` | `Tr (diag a · M · diag b · Mᴴ) = ∑ⱼₖ aⱼ bₖ Mⱼₖ (Mⱼₖ)*` |
| `trace_diag_mul_conj_real` | the same with real `overlap` weights |

`AqftAbuse/Umegaki.lean`:

| theorem | statement |
| --- | --- |
| `umegaki_spectral` | `0 ≤ ∑ⱼ pⱼ log pⱼ - ∑ⱼₖ overlap M j k · pⱼ log qₖ` |

`klein_kernel` is Klein's inequality with the spectral bookkeeping stripped
out; `umegaki_spectral` is Umegaki's relative entropy inequality stated on
spectral data — eigenvalues `p`, `q` and the unitary change of basis `M`
between the two eigenbases.  Double stochasticity is the sole property of the
eigenbases that the argument uses.

`AqftAbuse/Identification.lean` — the trace really is that sum:

| theorem | statement |
| --- | --- |
| `cfc_eq_conj` | `hA.cfc f = V · diag (f ∘ eigenvalues) · star V` |
| `self_eq_conj` | the spectral theorem, explicitly |
| `trace_conj_mul_conj` | `Tr (V Da V* · W Db W*) = Tr (Da M Db M*)`, `M = star V · W` |
| `trace_mul_cfc` | `Tr (A · hB.cfc g) = ∑ⱼₖ λⱼ g(μₖ) overlap M j k` |

`AqftAbuse/RelativeEntropy.lean` — density matrices:

| theorem | statement |
| --- | --- |
| `overlap_one` | the identity's overlap matrix is the Kronecker delta |
| `eigen_change_unitary` | `star V · W` is unitary |
| `sum_eigenvalues_eq_one` | unit trace gives eigenvalues summing to one |
| `umegaki_nonneg` | **`0 ≤ S(ρ‖σ)` for positive definite `ρ`, `σ` of unit trace** |
| `trace_self_log` | `Tr (ρ log ρ) = ∑ⱼ λⱼ log λⱼ` |

## Roadmap

**A. Umegaki — done.**  `umegaki_nonneg` is `S(ρ‖σ) ≥ 0`, reached from
`log x ≤ x - 1` with nothing else analytic added along the way.  Absent from
mathlib.

The hypotheses are asymmetric, as they should be: `ρ` need only be positive
**semi**definite — a state — while `σ` must be positive definite.  That is the
support condition `supp ρ ⊆ supp σ` when `σ` has full support, and
`0 log 0 = 0` falls out of `Real.log 0 = 0` rather than being imposed.

Still open within A: general `supp ρ ⊆ supp σ` without `σ` of full support.

**B. Finite-dimensional modular theory — largely done.**

| file | content |
| --- | --- |
| `Modular.lean` | `Δ_{σ\|ρ} y = σ y ρ⁻¹`, `L`/`R` commute, `araki_expectation`, `araki_nonneg` |
| `ModularSpectrum.lean` | `logRelModular`'s eigenvalue is the log of `Δ`'s |
| `Tomita.lean` | `S_Ψ y = (Ψ†)⁻¹ y† Ψ`, its characterisation, `Δ = S†S` |
| `RankOneSpan.lean` | the matrix units span; eigenvalues determine the operator |
| `ModularFlow.lean` | group law, and the flow depends only on the reference |
| `Polar.lean` | `Ψ = ρ^{1/2}` constructed, `S = J Δ^{1/2}`, `J 𝒜 J = 𝒜'` |
| `ComplexPowers.lean` | `hermFun`, `ρ^{it}`, and the flow as an ℝ-action |

`CFC.sqrt` supplies the square root, so the `ΨΨ† = Ψ†Ψ = ρ` hypothesis carried
through every earlier file is discharged rather than assumed, and
`araki_nonneg_sqrt` is about the actual vector.  The modular conjugation turns
out to be **just the adjoint**, `J y = y†`, which makes both the polar
decomposition and `J 𝒜 J = 𝒜'` one-line computations.

`Matrix.IsHermitian.cfc` is `ℝ`-valued and `CFC.rpow` gives real powers, so
neither reaches `x ↦ x^{it}`.  `hermFun` widens the codomain — a `𝕜`-valued
functional calculus built straight from the eigendecomposition — and its one
real theorem is that it is **multiplicative in `f`**, because `V† V = 1`
collapses the middle of a product.  The group law `ρ^{is} ρ^{it} = ρ^{i(s+t)}`,
the unitarity, and the flow being an `ℝ`-action are all corollaries of that.

Nothing analytic is open within B.

**C. Geometric modular action — the inversion.**

Rung B left the Unruh `2π` looking blocked on geometry a matrix algebra does
not have.  That was the wrong diagnosis.  Buchholz–Dreyer–Florig–Summers
([math-ph/9805026](https://arxiv.org/abs/math-ph/9805026)) run the implication
the other way: **the modular data generates the geometry.**  Their Condition of
Geometric Modular Action is

  `J_{W₁} ℜ(W₂) J_{W₁} = ℜ(W₁ ∘ W₂)`

and the hypothesis list is the point — no manifold, no metric, no Lorentz
group.  BDFS even weaken the net axiom: the index `(I, ≤)` need only be a
**partially ordered set**, with `i ↦ 𝒜ᵢ` an order-preserving bijection.  A
causal set, being a locally finite poset, qualifies.

`CGMA.lean` formalises that combinatorial core.  `S` is an opaque type and
`conj w` an opaque involution, because every step needs only involutivity and
injectivity; carrying Hilbert spaces would add hypotheses no theorem uses.

| group | content |
| --- | --- |
| `CGMA` | `circ_circ`: `w₁ ∘ (w₁ ∘ w₂) = w₂`, from `J² = 1` and injectivity alone |
| | `reflection`: every region acts on the index set as an involutive bijection |
| `CGMAWithCommutant` | `W ∘ W = W'` — wedge duality off the diagonal |
| `CausalReflections` | BDFS (3.4); gives `W'' = W` and the double commutant |
| `CGMAWithFlow` | flow stability induces an `ℝ`-action on the index set |
| `ModularStability` | `Δ_W^{it} ∈ 𝒥`, and the minimality it expresses |

Two things fall out that are usually assumed.  `commutant_commutant_alg` is von
Neumann's double-commutant identity as a *consequence* of (3.4) rather than a
hypothesis about weak closures — BDFS note they "deduce, not postulate,
locality and Haag duality".  And `modConj_lmul_modConj` from `Polar.lean` turns
out to be the `W₁ = W₂` instance of the CGMA condition: we proved its diagonal
before knowing the condition existed.

The index set turns out to be an **involutory rack, not a quandle**, and the
distinction is the commutant's doing.  `circ_self_eq_iff` says idempotency
`W ∘ W = W` holds exactly when an algebra equals its own commutant — for a
factor, the trivial one.  Self-distributivity does hold, but only given
`CovariantInvolutions` (`J_{W₁∘W₂} = J_{W₁}J_{W₂}J_{W₁}`), which is
Tomita–Takesaki plus `J` fixing `Ω` and *not* part of the CGMA.  So the one
axiom separating racks from quandles is precisely what wedge duality obstructs.

The `2π` is also not what it looked like.  It lives in Borchers' relation
`Δ^{it} V(ℓ) Δ^{-it} = V(e^{-2πt}ℓ)`, which BDFS call "precisely the
relationship which would result if `Δ^{it}` implemented the subgroup of boosts
leaving the wedge invariant" and which is **equivalent to the spectrum
condition**.  They then *derive* `α ∈ {±2π}`, and show Borchers already follows
from modular stability.  So the `2π` is what positivity of the energy looks
like algebraically — neither a convention nor an extra axiom.

Still open within C: the induced bijections are proved to form an `ℝ`-action,
**not** proved to be boosts.  That needs `ℝ⁴`, the translations `V(ℓ)`, and a
spectrum condition.

An audit note worth keeping.  The involution-side theorems depend on
`Classical.choice` **alone** — no `propext`, no `Quot.sound` — while anything
touching `ℝ` or `Subgroup` picks both up.  The geometric content of CGMA
really is combinatorics, and the audit detects exactly where analysis enters.
BDFS say the same thing in prose: "the *only* role played by the modular groups
`Δ_W^{it}` is to characterize algebraically the spectrum condition."

**D. Minkowski geometry — built from zero.**

Direct survey of mathlib at the pinned revision: `Lorentzian` appears
**nowhere**.  `LorentzGroup`, `rapidity`, `lightCone`, `timelike`, `spacelike`:
absent.  `Geometry/Manifold/` has a `Riemannian` directory and no
pseudo-Riemannian one.  No Stone's theorem, no one-parameter unitary group.
And every `Minkowski` in mathlib is *convex geometry* — the Minkowski gauge,
the geometry of numbers, the Minkowski inequality — none of it spacetime.
That name collision is a trap a careless grep walks straight into.

Built from zero, then, which is a size estimate rather than a verdict.  The
layer is wanted by more than this project, so it **depends on nothing else
here** — `Minkowski.lean` imports only Mathlib and `Wedge.lean` imports only
`Minkowski.lean`, checked in the build gate — and is meant to be extracted.

| file | content |
| --- | --- |
| `Minkowski.lean` | signature `(+,-,-,-)`, causal trichotomy, reverse Cauchy–Schwarz, cone convexity, null cone rulings |
| `Wedge.lean` | both wedges, the wedge as a convex cone, its null translation ray, causal complement |

Three things worth naming.

**Reverse Cauchy–Schwarz** without square roots.  Writing `s = spatial x y`,
`s² ≤ |x⃗|²|y⃗|²` and `|x⃗|² < (x⁰)²` give `s² < (x⁰y⁰)²`, hence `s < x⁰y⁰`,
which *is* `⟪x,y⟫ > 0`.  Staying with squares avoids `Real.sqrt` entirely.
With `smul_future` this makes the future cone a genuine convex cone — the
property any use of "lightcone overlap" rests on.  Promoting Lagrange's
identity from `nlinarith` hints to an explicit theorem is what then made the
*equality* case reachable: an estimate cannot say when it is tight.

**The null translations preserving a wedge form a single ray.**  For
future-directed lightlike `ℓ`, `|ℓ⁰| ≤ ℓ¹` forces `ℓ = (a,a,0,0)` with `a > 0`
— the null condition collides with the bound and leaves no room.  This is why
BDFS's Borchers relation carries one `ℓ` and one rate rather than a cone's
worth of them.

**Wedge duality is not a point-set equality.**  `W_R'` *strictly contains*
`W_L`: the edge `{x⁰ = x¹ = 0}` is spacelike to the whole wedge and lies in
neither, with the origin as witness.  The textbook identity holds for open
regions modulo the edge.  Which retroactively justifies rung C: AQFT fixes the
wedge involution combinatorially because the point-set version has a real
defect, and `CGMAWithCommutant`'s `W ∘ W = W'` never meets it.

**E. Full Araki, and the Lorentz group.**  Both blocked on the same chain, and
a direct survey corrected an earlier overstatement here.  mathlib *does* carry
an unbounded-operator foundation: `Analysis/InnerProductSpace/LinearPMap.lean`
gives partially defined operators, `LinearPMap.adjoint` (`T†`),
`IsFormalAdjoint`, `adjoint_isClosed`, and `IsSelfAdjoint` with
`dense_domain`.  What is missing is the **spectral theory above it**:

* `spectralMeasure`, `projectionValued` — **zero files**, the foundational gap;
* spectral theorem in infinite dimensions — `InnerProductSpace/Spectrum.lean`
  gives real eigenvalues and orthogonal eigenspaces, then *finite-dimensional*
  diagonalisation only;
* the operator **Cayley transform**, essential self-adjointness, deficiency
  indices, Stone's theorem, one-parameter unitary groups, the resolvent of an
  unbounded operator — all absent.

Two false leads for anyone repeating the survey: `Kato` in mathlib is
Kruskal–Katona and Katona circles, and `Cayley` is Cayley graphs and
Cayley–Hamilton.  Neither touches operator theory, exactly like `Minkowski`.

The dependency order is PVMs → spectral theorem → Stone → spectrum condition
→ Borchers → the `2π`.  The classical shortcut avoids PVMs entirely, and
that is what `Cayley.lean` does — see rung F.

**F. The Cayley transform — new ground.**

`U = (A - i)(A + i)⁻¹` sends an unbounded self-adjoint `A` to a **unitary**,
where mathlib's continuous functional calculus already lives.  Nothing in
mathlib builds it, and an extended search found no formalisation of the
unbounded spectral theorem or Stone's theorem in Lean, Isabelle or Coq either.
Isabelle's `Complex_Bounded_Operators` (Rodríguez Caballero & Unruh) is bounded
operators only; mathlib4 PR #29624 (Moritz Doll, who wrote `LinearPMap`) adds
resolvent *scaffolding* and has been open since September 2025, stopping at the
same step this file had to clear.

| result | statement |
| --- | --- |
| `norm_sub_smul_sq` | `‖(A - z)x‖² = ‖(A - Re z)x‖² + (Im z)²‖x‖²`, any `z` |
| `norm_sub_conj_smul_eq` | `‖(A - z̄)x‖ = ‖(A - z)x‖` |
| `isClosed_rangeSubZ` | the range of `A - z` is closed |
| `eq_zero_of_orthogonal_rangeSubZ` | and has trivial orthogonal complement |
| `bijective_subZ` | so `A - z` is **bijective** for non-real `z` |
| `cayley_bijective` | hence `U` is an isometric bijection — **unitary** |
| `cayleyUnitary` | `U` as a unitary element of `E →L[ℂ] E`, `IsStarNormal` |
| `cayley_eq_self_imp_zero` | `1` is not an eigenvalue of `U` |

Three things are worth pulling out.

**The estimate needs only symmetry.**  `‖(A - z)x‖² = ‖(A - Re z)x‖² + (Im z)²‖x‖²`
holds because `⟪A x - (Re z)·x, x⟫` is real, so the real and imaginary shifts do
not interact.  No spectral theory, no completeness.  Self-adjointness enters in
exactly one place — moving a vector orthogonal to the range *into* the domain —
and that is precisely where a merely symmetric operator fails, its defect
measured by the deficiency index.

**`±i` was never two cases.**  Conjugation flips `Im z` and the estimate sees
only its square, so `‖(A - z̄)x‖ = ‖(A - z)x‖` is one line.  The orthogonality
step lands on `A y = z̄·y`, so it is the bound *at* `z̄` that closes it — which
is why the two signs travelled together through every earlier draft.  Doing it
at general `z` also deleted an estimate: `A x = (A - z)x + z·x` is a sum of two
Cauchy sequences, so the `A`-side needed no separate bound at all.

**Carrying `A - z` as a `LinearMap` on the domain submodule**, rather than as a
shifted `LinearPMap`, is what made `Submodule.orthogonal_eq_bot_iff` and then
`LinearEquiv.ofBijective` apply.  The same choice paid twice, and it is why
#29624's `inverseLM` turned out not to be needed.

**The pullback, and Stone — parked.**

`range_sub_cayley` shows `range (1 - U) = A.domain`, so recovering `A` from
`U` is algebraic.  The bounded calculus `fcalc` exists and commutes with `A`.
But the Cayley pullback of `e^{itx}` has different limits at the two ends of
the line, so `e^{itA}` is **not** in that calculus and Stone's theorem cannot
be read off it.

Stone was then started by the resolvent route, and stopped part-way:

| step | result | status |
| --- | --- | --- |
| 1 | `norm_yosidaFactor_apply_le`: `(I - isA)⁻¹` is a contraction | done |
| 2 | `norm_yosidaPow_apply_le`: so are its powers, uniformly | done |
| 3 | `norm_yosidaFactor_sub_self_le`: `‖R_s x - x‖ ≤ \|s\|‖A x‖` on the domain | done |
| 4 | `exists_delta_norm_yosidaFactor_sub_self_lt`: `R_s → 1` strongly | done |
| 5a | `norm_pow_apply_sub_pow_apply_le`: telescoping for commuting contractions | done |
| 5b | `resolventCLM_commute`, from the first resolvent identity | done |
| 5c | `yosidaApprox`: `A_s = (R_s - 1)/(is)` is bounded, `A_s → A` on the domain | done |
| 6 | `exp (it A_s)` by the bounded power series | **not started** |
| 7 | its unitarity — needs `A_s` self-adjoint, which is unchecked | **not started** |
| 8 | convergence as `s → 0`, and the group law | **not started** |

Every listed step is a proved theorem; the theorem named Stone is not.  It is
parked because it gates nothing currently in reach: it is only needed for
`Δ^{it}` with `Δ` unbounded, which first needs infinite-dimensional
Tomita–Takesaki.

**The causal order and a concrete net.**

`CausalOrder.lean` defines `x ≼ y` on Minkowski space as `y - x` in the closed
future cone and proves it a partial order (`causalPartialOrder`), with
Alexandrov intervals and `segment_subset_interval` showing local finiteness
fails in the continuum.  `WedgeNet.lean` instantiates `CGMA` on the two
wedges with the geometric reflection as the involution, and packages
Borchers' containment `W + ℓ ⊆ W` as `WedgeTranslation`.

**G. Physical statements — what the positivity chain says.**

Rungs A to F are machinery.  These three files are the first that state
something a physicist would recognise, and none of them needs anything past
rung A.

| file | result | statement |
| --- | --- | --- |
| `Bekenstein.lean` | `bekenstein_bound` | `S(ρ) - S(σ) ≤ ⟨K_σ⟩_ρ - ⟨K_σ⟩_σ`, with `K_σ = -log σ` |
| | `bekenstein_gap` | `ΔK - ΔS = S(ρ‖σ)`, an identity for any Hermitian pair |
| `Gibbs.lean` | `gibbs_variational` | `⟨log P⟩_ρ + S(ρ) ≤ log Tr P` |
| | `gibbs_gap` | the defect is `S(ρ ‖ P / Tr P)` |
| | `gibbs_attained` | equality at the Gibbs state, so it is a maximum |
| `FinsterJensen.lean` | `finsterEntropy_nonneg` | `log ⨍ exp(βγ) dμ ≥ 0` when `⨍ γ dμ = 0` |
| | `finsterEntropy_eq_zero_iff` | zero iff `βγ = 0` almost everywhere |
| `FinsterEntanglement.lean` | `entanglement_nonpos_of_subadditive` | subadditivity of the localised entropy forces `ℰ ≤ 0` |
| | `excess_nonneg_iff` | at a fixed configuration, `ℰ ≥ 0` iff `⨍eˣ·⨍eʸ ≤ ⨍eˣeʸ` |
| | `excess_cancel_neg`, `excess_self_pos` | both signs occur |
| | `cgf_add_cgf_nonneg` | only the sum over a region and its complement is controlled |

**Bekenstein.**  Casini's form of the bound is positivity of relative entropy
against the vacuum.  `bekenstein_gap` holds with no positivity or
normalisation hypothesis, so the defect in the bound *is* the relative
entropy; only its sign needs states.

**Gibbs.**  `log Tr P = max_ρ { ⟨log P⟩_ρ + S(ρ) }`: the log-exponential
functional is the Legendre dual of entropy, with relative entropy to the
tilted reference as the exact defect.  That is the link between the two shapes
of entropy in play — Araki's is a relative entropy, Finster's is a log of an
averaged exponential.

**Finster.**  The positivity claim in *A Notion of Entropy for Causal Fermion
Systems*, and its equality case.  Scope matters here: `γ` is an arbitrary
integrable function and `μ` an arbitrary finite non-zero measure.  The surface
layer integral, the unitary group and the integrability of `γ` on it are
hypotheses, not constructions, so this verifies the Jensen step and nothing
else about causal fermion systems.  His open questions are taken up in the next file.

**Finster's entanglement entropy.**  He leaves open whether the localised
entropy is subadditive and whether `ℰ(V) = 𝒮(total) - 𝒮(V) - 𝒮(M ∖ V)` is
non-negative.  Three things follow from the definitions alone.  The two
properties pull in opposite directions: subadditivity over `V` and its
complement *is* `ℰ ≤ 0`, so both together force `ℰ = 0`.  At a fixed
configuration the sign of `ℰ` is the sign of a covariance of `eˣ` and `eʸ`
under the reference measure, and both signs occur, so no Jensen-type argument
can settle it.  And the zero-mean constraint is imposed on the total only, so
his positivity proof does not cover the localised entropy of a single region.

`excess_add_const` adds that the quantity is blind to constant shifts of
either region's exponent, so the admissibility constraint cannot affect its
sign.

**The smallest causal fermion system.**  `CausalFermion.lean` proves that in
spin dimension one the Lagrangian is a function of the trace `t` and
determinant `d` of `xy` alone,
`ℒ = ½ max (t² - 4d) 0 + κ max t² (4d)`, with the two branches being timelike
and spacelike separation.  `experiments/cfs_small.py` uses that closed form
(checked there against direct eigenvalues to `1e-15`) on a two-dimensional
Hilbert space, where the points of `ℱ` are a sphere and unitaries act as
rotations.  Monte Carlo over Haar measure, 244 random configurations: 134 give
a negative value and 95 a positive one, each beyond four standard errors.
Regions on opposite sides of the time cut are anticorrelated and give a
negative value; regions on the same side give a positive one.  That is
numerical evidence, not a theorem, and the point configurations are not
minimisers of the causal action.

**On a proven minimiser.**  Finster and Schiefeneder (arXiv:1012.1589,
Corollary 6.1) prove that for `τ ≤ √2` the octahedron with equal weights is a
minimiser of the causal action on this sphere.  Taking it as both vacuum and
interacting system, and averaging over the whole rotation group:

* `experiments/cfs_octahedron.py` enumerates every admissible configuration
  (57164 of them).  The fixed-configuration value is negative in about 98% and
  positive in under 1%.
* `experiments/cfs_octahedron_inf.py` then takes his infimum over past sets.
  With the whole group the infimum over `h` is trivial by Haar invariance.  The
  result flips: `ℰ > 0` for all 62 regions and all 8 vacuum past sets tried.
* `experiments/cfs_decomp.py` shows why.  The total entropy is about `+0.001`,
  but every one of the 186 localised entropies computed is **negative**, down
  to `-3.6`.  The infimum pushes the region into the future, where its surface
  layer integral is `≤ 0` (`cgf_nonpos_of_nonpos`, `cgf_neg_of_nonpos`).

So in this model `ℰ ≥ 0` holds, but only as the artefact
`entanglement_nonneg_of_localized_nonpos` describes, and subadditivity fails.
The localised entropy of the vacuum against itself is negative.

Deviations from his setup, any of which could change this: the whole group
instead of his subset `𝒢^{t₀}`; every subset allowed as a past set; no time
cutoff; `κ = 0` and the compact setting, which is where the octahedron is
proved minimal.  Monte Carlo, not proof.

**With the restrictions.**  `experiments/cfs_restricted.py` tightens two of
those deviations.  (A) Past sets limited to the 44 half-space cuts of the
octahedron, for both the vacuum past set and the minimisation: the localised
entropy is still negative for every region (56 of 62 when the past set is a
face, the rest zero).  (B) The group also limited to a shell around his
`𝒢^{t₀}`, using `h = 1` only, which gives upper bounds on the localised
entropies: again negative for every region, at shell widths of 2% and 0.2%.
The shell does not thin out as it should — the total vanishes exactly on a
positive-measure set of rotations — so his codimension-one requirement fails
for this discrete measure, as his remark on non-continuum spacetimes
anticipates.  When the past set is a face of the octahedron the total vanishes
for *every* rotation, by antipodal symmetry, so the cancelling case `Y = -X`
is realised exactly.

`vacuum_dilemma` records what needs no model at all: he proves the total
entropy is zero in the vacuum, so there `ℰ(V) = -(𝒮(V) + 𝒮(M ∖ V))`, and
`ℰ ≥ 0` with both localised entropies `≥ 0` forces all three to vanish.

**On a continuous minimiser.**  The octahedron is a discrete measure, which
his unsoftened definition does not cover.  `experiments/cfs_continuous.py`
uses the continuous minimiser of Finster–Schiefeneder's Example 6.1 (a density
on three zonal bands, `τ < 1.00157`), with time the polar angle, past sets its
level sets, his sign-change definition of the group subset, and regions `V`
that are wedges in the azimuth.

There the answer is the other horn of the dilemma.  For a generically timelike
minimiser `∫ 𝒟(x,y) dρ(y)` is constant on all of `ℱ`, so the total surface
layer integral is `ν₀·(ρ̃(Ω̃) - ρ(Ω))` and does not depend on the unitary at
all (checked: standard deviation `1e-10` over 50000 rotations).  Hence his
group subset is the whole group, the total entropy is exactly zero, and a
region and its complement have exponents summing to a constant —
`excess_neg_of_add_eq_const`.  Each wedge has zero mean, so its localised
entropy is `≥ 0`, and `ℰ = -(𝒮(V) + 𝒮(M ∖ V)) < 0`: in all 18 cases tried
(three time cuts, three wedge sizes, `β = 1, 5`), for instance
`-0.01622 ± 0.00001` and `-0.39087 ± 0.00030`.

So across the two proven minimisers both failures appear: negative localised
entropy on the octahedron, negative entanglement entropy on the continuous
one.  Not implemented here: his time cutoff `η` (taken to be 1) and `κ > 0`.

**Between different minimisers.**  All of the above compares a vacuum with
itself, where the total entropy is trivially zero.  `experiments/cfs_pairs.py`
takes two different minimisers at `τ = 1.2` — octahedron, tetrahedron and cube
with equal weights, each checked in the script against the hypotheses of
Finster–Schiefeneder's Corollary 4.12 and against the minimal action `ν₀`.
(At `τ` near 1 this would be vacuous: when `ℒ = 𝒟` for all pairs the total
between any two generically timelike minimisers is independent of the unitary.)

In eleven combinations of vacuum past set and interacting system the total
entropy is small and non-negative, up to `+0.0017`.  The localised entropy is
negative for the large majority of regions in every combination, with `ℰ > 0`
there for the reason already described.  With the tetrahedron as vacuum some
regions go the other way and give `ℰ < 0` (6 of 62 against the octahedron, 14
of 254 against the cube).  Both failures occur, sometimes within one pair.

This does **not** resolve his questions.  `X` and `Y` are arbitrary functions
at one configuration; whether actual surface layer integrals realise the
cancelling or agreeing cases, and what his nested infima and `liminf` do, is
not addressed.

## Building

`lake exe cache get` before the first build, or the mathlib compile will take
hours.  Pinned to `leanprover/lean4:v4.32.2` and the matching mathlib revision.

## Sources

* Araki, *Relative entropy of states of von Neumann algebras* (1976, 1977)
* Witten, *Notes on Some Entanglement Properties of Quantum Field Theory*,
  [arXiv:1803.04993](https://arxiv.org/abs/1803.04993)
* Casini, *Relative entropy and the Bekenstein bound*,
  [arXiv:0804.2182](https://arxiv.org/abs/0804.2182)
* Finster, *A Notion of Entropy for Causal Fermion Systems*,
  [arXiv:2103.14980](https://arxiv.org/abs/2103.14980)
* Finster, Schiefeneder, *On the support of minimizers of causal variational
  principles*, [arXiv:1012.1589](https://arxiv.org/abs/1012.1589)
* Buchholz, Dreyer, Florig, Summers, *Geometric modular action and spacetime
  symmetry groups*, [math-ph/9805026](https://arxiv.org/abs/math-ph/9805026)
* Bisognano, Wichmann, *On the duality condition for a Hermitian scalar
  field*, J. Math. Phys. 16 (1975) 985
