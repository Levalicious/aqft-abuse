/-
# Identifying `Tr (ρ · f σ)` with the overlap-weighted double sum

The inequality is already proved (`umegaki_spectral`).  What is missing is that
the spectral expression it is stated on really is the trace.  mathlib writes
the Hermitian functional calculus as a conjugation,

  `hA.cfc f = V · diag (f ∘ eigenvalues) · Vᴴ`,

so a product of two such conjugations can be cycled under the trace until it
matches `trace_diag_mul_conj_real`, with `M = Vᴴ W` the change of basis.
-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import AqftAbuse.TraceExpansion

namespace AqftAbuse

open Matrix Finset Unitary

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

/-- `Matrix.IsHermitian.cfc` written as an explicit triple product. -/
theorem cfc_eq_conj (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hA.cfc f = (hA.eigenvectorUnitary : Matrix n n 𝕜)
        * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : 𝕜))
        * star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
  rw [Matrix.IsHermitian.cfc, conjStarAlgAut_apply]
  rfl

/-- The spectral theorem in the same explicit form. -/
theorem self_eq_conj (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n 𝕜)
        * diagonal (fun i => ((hA.eigenvalues i : ℝ) : 𝕜))
        * star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [conjStarAlgAut_apply]
  rfl

/-- **Cycling two conjugations under the trace.**  The two outer unitaries
collapse into a single change of basis `M = star V * W`. -/
theorem trace_conj_mul_conj (V W : Matrix n n 𝕜) (a b : n → 𝕜) :
    trace ((V * diagonal a * star V) * (W * diagonal b * star W))
      = trace (diagonal a * (star V * W) * diagonal b * star (star V * W)) := by
  have hstar : star (star V * W) = star W * V := by
    rw [star_mul, star_star]
  rw [hstar]
  have hassoc : (V * diagonal a * star V) * (W * diagonal b * star W)
      = V * (diagonal a * (star V * W) * diagonal b * (star W)) := by
    noncomm_ring
  rw [hassoc, trace_mul_comm]
  congr 1
  noncomm_ring

/-- **The identification.**  For Hermitian `A`, `B` the trace of `A` against
any function of `B` is the overlap-weighted double sum over their spectra. -/
theorem trace_mul_cfc (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    trace (A * hB.cfc g) =
      ((∑ j, ∑ k, hA.eigenvalues j * g (hB.eigenvalues k)
          * overlap (star (hA.eigenvectorUnitary : Matrix n n 𝕜)
              * (hB.eigenvectorUnitary : Matrix n n 𝕜)) j k : ℝ) : 𝕜) := by
  conv_lhs => rw [self_eq_conj hA, cfc_eq_conj hB g]
  rw [trace_conj_mul_conj, trace_diag_mul_conj_real]

#print axioms cfc_eq_conj
#print axioms self_eq_conj
#print axioms trace_conj_mul_conj
#print axioms trace_mul_cfc

end AqftAbuse
