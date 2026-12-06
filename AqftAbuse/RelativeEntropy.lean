/-
# Umegaki relative entropy of density matrices

`S(ρ‖σ) = Tr ρ (log ρ - log σ) ≥ 0`, for positive definite density matrices.

This is the finite-dimensional case of Araki's relative entropy, and it is
reached from `log x ≤ x - 1` with nothing else analytic added along the way:

  `log_le_sub_one` → `neg_term_le` → `klein_kernel` → `umegaki_spectral`

with `overlap_doublyStochastic` supplying the weights and `trace_mul_cfc`
identifying the trace with the spectral sum.
-/

import AqftAbuse.Umegaki
import AqftAbuse.Identification
import Mathlib.Analysis.Matrix.PosDef

namespace AqftAbuse

open Matrix Finset Unitary
open scoped ComplexOrder

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- The overlap matrix of the identity is the Kronecker delta. -/
theorem overlap_one (j k : n) :
    overlap (1 : Matrix n n 𝕜) j k = if j = k then 1 else 0 := by
  rw [overlap, Matrix.one_apply]
  split <;> simp

/-- A row of identity weights collapses a sum to its diagonal term. -/
theorem sum_mul_overlap_one (f : n → n → ℝ) (j : n) :
    ∑ k, f j k * overlap (1 : Matrix n n 𝕜) j k = f j j := by
  rw [Finset.sum_congr rfl fun k _ => by rw [overlap_one (𝕜 := 𝕜)]]
  simp

/-- `star V * W` is unitary when `V` and `W` are. -/
theorem starMul_mem_unitary (V W : unitary (Matrix n n 𝕜)) :
    (star (V : Matrix n n 𝕜) * (W : Matrix n n 𝕜)) ∈ unitary (Matrix n n 𝕜) :=
  mul_mem (star_mem V.2) W.2

/-- The change of basis between two eigenbases is unitary. -/
theorem eigen_change_unitary {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (star (hA.eigenvectorUnitary : Matrix n n 𝕜)
        * (hB.eigenvectorUnitary : Matrix n n 𝕜)) ∈ unitary (Matrix n n 𝕜) :=
  starMul_mem_unitary _ _

/-- Eigenvalues of a positive definite density matrix sum to one. -/
theorem sum_eigenvalues_eq_one {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (htr : A.trace = 1) : ∑ i, hA.eigenvalues i = 1 := by
  have h : ((∑ i, hA.eigenvalues i : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
    push_cast
    rw [← hA.trace_eq_sum_eigenvalues, htr]
  exact_mod_cast h

/-- **Umegaki's relative entropy is non-negative.**

`ρ` need only be positive *semi*definite — a state — while `σ` must be
positive definite.  That asymmetry is the support condition `supp ρ ⊆ supp σ`
in the case where `σ` has full support, and it is where `0 log 0 = 0` does its
work. -/
theorem umegaki_nonneg {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    0 ≤ (∑ j, hρ.1.eigenvalues j * Real.log (hρ.1.eigenvalues j))
          - ∑ j, ∑ k, overlap (star (hρ.1.eigenvectorUnitary : Matrix n n 𝕜)
                * (hσ.1.eigenvectorUnitary : Matrix n n 𝕜)) j k
              * (hρ.1.eigenvalues j * Real.log (hσ.1.eigenvalues k)) := by
  obtain ⟨hM₁, hM₂⟩ := eigen_change_unitary hρ.1 hσ.1
  exact umegaki_spectral (fun j => hρ.eigenvalues_nonneg j) (fun k => hσ.eigenvalues_pos k)
    (sum_eigenvalues_eq_one hρ.1 hρtr) (sum_eigenvalues_eq_one hσ.1 hσtr) hM₂ hM₁

/-- The first term above is `Tr (ρ log ρ)`, via `trace_mul_cfc` at `A = B = ρ`. -/
theorem trace_self_log {ρ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) :
    trace (ρ * hρ.cfc Real.log) =
      ((∑ j, hρ.eigenvalues j * Real.log (hρ.eigenvalues j) : ℝ) : 𝕜) := by
  rw [trace_mul_cfc hρ hρ Real.log]
  congr 1
  have hone : star (hρ.eigenvectorUnitary : Matrix n n 𝕜)
      * (hρ.eigenvectorUnitary : Matrix n n 𝕜) = 1 := hρ.eigenvectorUnitary.2.1
  rw [hone]
  exact Finset.sum_congr rfl fun j _ =>
    sum_mul_overlap_one (𝕜 := 𝕜)
      (fun a b => hρ.eigenvalues a * Real.log (hρ.eigenvalues b)) j

#print axioms overlap_one
#print axioms sum_mul_overlap_one
#print axioms eigen_change_unitary
#print axioms sum_eigenvalues_eq_one
#print axioms umegaki_nonneg
#print axioms trace_self_log

end AqftAbuse
