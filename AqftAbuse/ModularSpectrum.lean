/-
# `logRelModular` really is a logarithm of `relModular`

`Modular.lean` *defines* `logRelModular lσ lρ = L_{lσ} - R_{lρ}` and leaves
open whether it is the logarithm of `Δ = L_σ ∘ R_{ρ⁻¹}`.  This file settles it
spectrally, which in finite dimensions is the whole content.

Both superoperators are diagonal in the same basis.  For `w` an eigenvector of
`σ` and `v` a left eigenvector of `ρ`, the rank-one matrix `E = w vᵀ` satisfies

  `Δ E = (q / p) • E`  and  `logRelModular E = (log q - log p) • E`

so the eigenvalue of `logRelModular` is the logarithm of the eigenvalue of `Δ`,
eigenvector by eigenvector.  `log (q / p) = log q - log p` is where the two
meet, and it is the same `Real.log` identity that `row_split` already used on
rung A.

What is still *not* proved: that these rank-one matrices span, i.e. that the
two superoperators are diagonalised simultaneously and not merely agree on a
family of common eigenvectors.  That is a dimension count, recorded as open.
-/

import AqftAbuse.Modular

namespace AqftAbuse

open Matrix Finset

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ## Joint eigenvectors of the two actions -/

omit [DecidableEq n] in
/-- Left multiplication acts on a rank-one matrix through its left factor. -/
theorem mul_rankOne {σ : Matrix n n 𝕜} {w : n → 𝕜} {q : 𝕜} (v : n → 𝕜)
    (hw : σ *ᵥ w = q • w) : σ * vecMulVec w v = q • vecMulVec w v := by
  rw [mul_vecMulVec, hw]
  ext i j
  simp [vecMulVec, Matrix.smul_apply, mul_assoc]

omit [DecidableEq n] in
/-- Right multiplication acts through the right factor. -/
theorem rankOne_mul {ρ : Matrix n n 𝕜} {v : n → 𝕜} {p : 𝕜} (w : n → 𝕜)
    (hv : v ᵥ* ρ = p • v) : vecMulVec w v * ρ = p • vecMulVec w v := by
  rw [vecMulVec_mul, hv]
  ext i j
  simp [vecMulVec, Matrix.smul_apply, mul_left_comm]

/-! ## The two superoperators on such a vector -/

omit [DecidableEq n] in
/-- `logRelModular` is diagonal on a joint eigenvector, with eigenvalue the
*difference* of the two. -/
theorem logRelModular_rankOne {lσ lρ : Matrix n n 𝕜} {w v : n → 𝕜} {α β : 𝕜}
    (hw : lσ *ᵥ w = α • w) (hv : v ᵥ* lρ = β • v) :
    logRelModular lσ lρ (vecMulVec w v) = (α - β) • vecMulVec w v := by
  rw [logRelModular, lmul, rmul, mul_rankOne v hw, rankOne_mul w hv, sub_smul]

/-- `relModular` is diagonal on the same vector, with eigenvalue the *product*. -/
theorem relModular_rankOne {σ ρ : Matrix n n 𝕜} {w v : n → 𝕜} {q r : 𝕜}
    (hw : σ *ᵥ w = q • w) (hv : v ᵥ* ρ⁻¹ = r • v) :
    relModular σ ρ (vecMulVec w v) = (q * r) • vecMulVec w v := by
  rw [relModular_eq, lmul, rmul, rankOne_mul w hv, Matrix.mul_smul,
    mul_rankOne v hw, smul_smul, mul_comm]

/-! ## The logarithm relation -/

/-- **`logRelModular` takes the logarithm of `relModular`'s eigenvalue.**

On a joint eigenvector where `Δ` has eigenvalue `q / p` with `q, p > 0`, the
operator `logRelModular` has eigenvalue `Real.log (q / p)`.  This is the sense
in which it is the logarithm of `Δ`, in finite dimensions. -/
theorem logRelModular_eigenvalue_eq_log {σ ρ lσ lρ : Matrix n n 𝕜}
    {w v : n → 𝕜} {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hwσ : σ *ᵥ w = (q : 𝕜) • w) (hvρ : v ᵥ* ρ⁻¹ = ((p⁻¹ : ℝ) : 𝕜) • v)
    (hwl : lσ *ᵥ w = ((Real.log q : ℝ) : 𝕜) • w)
    (hvl : v ᵥ* lρ = ((Real.log p : ℝ) : 𝕜) • v) :
    relModular σ ρ (vecMulVec w v) = (((q / p : ℝ) : 𝕜)) • vecMulVec w v ∧
      logRelModular lσ lρ (vecMulVec w v)
        = ((Real.log (q / p) : ℝ) : 𝕜) • vecMulVec w v := by
  constructor
  · rw [relModular_rankOne hwσ hvρ]
    congr 1
    push_cast
    rw [div_eq_mul_inv]
  · rw [logRelModular_rankOne hwl hvl]
    congr 1
    rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
    push_cast
    ring

#print axioms mul_rankOne
#print axioms rankOne_mul
#print axioms logRelModular_rankOne
#print axioms relModular_rankOne
#print axioms logRelModular_eigenvalue_eq_log

end AqftAbuse
