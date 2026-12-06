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

**A. Umegaki — done.**  `umegaki_nonneg` is `S(ρ‖σ) ≥ 0` for positive definite
density matrices, reached from `log x ≤ x - 1` with nothing else analytic
added along the way.  Absent from mathlib.

Still open within A: the hypotheses are strict positivity of both spectra.
Real Umegaki needs only `supp ρ ⊆ supp σ`, with `0 log 0 = 0`.  Relaxing the
condition on `ρ` is nearly free — `klein_kernel` already tolerates `pⱼ = 0` —
but relaxing it on `σ` needs the support condition handled properly.

**B. Finite-dimensional modular theory.**  Tomita operator `S_Ψ a|Ψ⟩ = a†|Ψ⟩`
for a cyclic separating vector, polar decomposition `S_Ψ = J_Ψ Δ_Ψ^{1/2}`, the
modular automorphism group `Δ^{is} 𝒜 Δ^{-is} = 𝒜`, and Araki's
`S_{Ψ|Φ} = -⟨Ψ| log Δ_{Ψ|Φ} |Ψ⟩` reducing to Umegaki.  Everything bounded.

**C. Full Araki.**  Blocked: a genuine Type III `Δ` is unbounded, and mathlib
has essentially no unbounded operator theory.  Not a scoping choice — a missing
prerequisite.

## Building

`lake exe cache get` before the first build, or the mathlib compile will take
hours.  Pinned to `leanprover/lean4:v4.32.2` and the matching mathlib revision.

## Sources

* Araki, *Relative entropy of states of von Neumann algebras* (1976, 1977)
* Witten, *Notes on Some Entanglement Properties of Quantum Field Theory*,
  [arXiv:1803.04993](https://arxiv.org/abs/1803.04993)
* Casini, *Relative entropy and the Bekenstein bound*,
  [arXiv:0804.2182](https://arxiv.org/abs/0804.2182)
