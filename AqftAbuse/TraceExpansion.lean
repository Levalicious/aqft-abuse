/-
# Trace of a conjugated pair of diagonals

The bridge from `klein_kernel` to Umegaki's relative entropy is one computation:

  `Tr (diag a · M · diag b · Mᴴ) = ∑ⱼₖ aⱼ bₖ ‖Mⱼₖ‖²`

With `a` the eigenvalues of `ρ`, `b` the log-eigenvalues of `σ`, and `M` the
change of basis between the two eigenbases, the right-hand side is exactly the
double sum Klein's kernel takes.  Nothing spectral happens here — this is
bookkeeping about diagonal matrices.
-/

import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import AqftAbuse.Overlap

namespace AqftAbuse

open Matrix Finset

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Entrywise form of `diag a · M · diag b`. -/
theorem diag_mul_mul_diag_apply (a b : n → 𝕜) (M : Matrix n n 𝕜) (j k : n) :
    (diagonal a * M * diagonal b) j k = a j * M j k * b k := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq,
    Finset.sum_ite_eq', mul_comm, mul_left_comm]

/-- **The bridge identity.**  Conjugating a diagonal by `M` and pairing with
another diagonal produces the overlap-weighted double sum. -/
theorem trace_diag_mul_conj (a b : n → 𝕜) (M : Matrix n n 𝕜) :
    trace (diagonal a * M * diagonal b * Mᴴ) =
      ∑ j, ∑ k, a j * b k * (M j k * star (M j k)) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diag_mul_mul_diag_apply, Matrix.conjTranspose_apply]
  ring

omit [Fintype n] [DecidableEq n] in
/-- `z * star z` is the squared norm, as an element of `𝕜`. -/
theorem mul_star_eq_overlap (M : Matrix n n 𝕜) (j k : n) :
    M j k * star (M j k) = ((overlap M j k : ℝ) : 𝕜) := by
  rw [RCLike.star_def, RCLike.mul_conj, overlap]
  push_cast
  ring

/-- The same identity with the weights exposed as real overlaps. -/
theorem trace_diag_mul_conj_real (a b : n → ℝ) (M : Matrix n n 𝕜) :
    trace (diagonal (fun i => (a i : 𝕜)) * M * diagonal (fun i => (b i : 𝕜)) * Mᴴ) =
      ((∑ j, ∑ k, a j * b k * overlap M j k : ℝ) : 𝕜) := by
  rw [trace_diag_mul_conj]
  push_cast
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_star_eq_overlap]

#print axioms diag_mul_mul_diag_apply
#print axioms trace_diag_mul_conj
#print axioms mul_star_eq_overlap
#print axioms trace_diag_mul_conj_real

end AqftAbuse
