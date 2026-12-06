/-
# Umegaki relative entropy, spectral form

Assembling the pieces:

  * `klein_kernel`             — doubly stochastic weights give the inequality,
  * `overlap_doublyStochastic` — a unitary supplies such weights,
  * `trace_diag_mul_conj_real` — the trace of conjugated diagonals *is* that sum.

This file does the first two.  For density matrices `ρ`, `σ` with eigenvalues
`p`, `q` and change of basis `M = Vᴴ W` between their eigenbases,

  `Tr ρ (log ρ - log σ) = ∑ⱼ pⱼ log pⱼ - ∑ⱼₖ ‖Mⱼₖ‖² pⱼ log qₖ`

and the statement below is that this is non-negative.  That is Umegaki's
relative entropy — the finite-dimensional case of Araki's, and what
`S_{Ψ|Φ} ≥ 0` reduces to when the Hilbert space is finite dimensional.
-/

import AqftAbuse.PositivityChain
import AqftAbuse.Overlap

namespace AqftAbuse

open Matrix Finset PositivityChain

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Splitting `log (pⱼ / qₖ)` across the weights of one row. -/
theorem row_split {p q : n → ℝ} (c : n → n → ℝ)
    (hp : ∀ j, 0 < p j) (hq : ∀ k, 0 < q k) (hrow : ∀ j, ∑ k, c j k = 1) (j : n) :
    ∑ k, c j k * (p j * Real.log (p j / q k))
      = p j * Real.log (p j) - ∑ k, c j k * (p j * Real.log (q k)) := by
  have hterm : ∀ k ∈ (univ : Finset n),
      c j k * (p j * Real.log (p j / q k))
        = c j k * (p j * Real.log (p j)) - c j k * (p j * Real.log (q k)) := by
    intro k _
    rw [Real.log_div (ne_of_gt (hp j)) (ne_of_gt (hq k))]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow j, one_mul]

/-- **Umegaki relative entropy is non-negative**, in spectral form.

`p` and `q` are the eigenvalues of two density matrices, `M` the unitary change
of basis between their eigenbases, and `overlap M j k = ‖Mⱼₖ‖²`. -/
theorem umegaki_spectral {p q : n → ℝ} {M : Matrix n n 𝕜}
    (hp : ∀ j, 0 < p j) (hq : ∀ k, 0 < q k)
    (hps : ∑ j, p j = 1) (hqs : ∑ k, q k = 1)
    (hM₁ : M * star M = 1) (hM₂ : star M * M = 1) :
    0 ≤ (∑ j, p j * Real.log (p j))
          - ∑ j, ∑ k, overlap M j k * (p j * Real.log (q k)) := by
  obtain ⟨hcnn, hrow, hcol⟩ := overlap_doublyStochastic hM₁ hM₂
  have key : 0 ≤ ∑ j, ∑ k, overlap M j k * (p j * Real.log (p j / q k)) :=
    klein_kernel p q (overlap M) (fun j => (hp j).le) hq hcnn hrow hcol hps hqs
  have expand : ∑ j, ∑ k, overlap M j k * (p j * Real.log (p j / q k))
      = (∑ j, p j * Real.log (p j))
          - ∑ j, ∑ k, overlap M j k * (p j * Real.log (q k)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => row_split (overlap M) hp hq hrow j
  rwa [expand] at key

#print axioms row_split
#print axioms umegaki_spectral

end AqftAbuse
