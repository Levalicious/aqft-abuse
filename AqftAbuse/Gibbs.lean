/-
# The Gibbs variational principle

For a positive definite `P` (think `P = e^{A}`) and any state `ρ`,

  `⟨log P⟩_ρ + S(ρ) ≤ log Tr P`

with equality at the Gibbs state `σ = P / Tr P`.  So

  `log Tr e^{A} = sup_ρ { ⟨A⟩_ρ + S(ρ) }`

which says the **log-exponential functional is the Legendre dual of entropy**.
And the gap is not just non-negative, it is identified:

  `log Tr P - (⟨log P⟩_ρ + S(ρ)) = S(ρ ‖ σ)`.

This is the bridge between two shapes that had only been compared in prose.
Finster's entropy for causal fermion systems is a log of an averaged
exponential — a cumulant generating functional — not a `Tr ρ log ρ`.  Araki's
is a relative entropy.  The identity above is the non-commutative
Donsker–Varadhan statement that the first shape is the convex dual of the
second, with the relative entropy to the tilted reference as the exact defect.
-/

import AqftAbuse.Bekenstein
import Mathlib.Analysis.Matrix.Order

namespace AqftAbuse

open Matrix Finset Unitary
open scoped ComplexOrder MatrixOrder

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The partition function `Z = Tr P`, as a real number. -/
noncomputable def partition (P : Matrix n n 𝕜) : ℝ := RCLike.re P.trace

/-- **`log (c P) = log c + log P`** for the matrix logarithm. -/
theorem cfc_log_smul {P : Matrix n n 𝕜} (hP : P.PosDef) {c : ℝ} (hc : 0 < c)
    (hcP : (c • P).IsHermitian) :
    hcP.cfc Real.log = Real.log c • (1 : Matrix n n 𝕜) + hP.1.cfc Real.log := by
  rw [← hcP.cfc_eq, ← hP.1.cfc_eq]
  have hsa : IsSelfAdjoint P := hP.1.isSelfAdjoint
  have hsp : ∀ x ∈ spectrum ℝ P, x ≠ 0 := by
    intro x hx h0
    subst h0
    exact spectrum.zero_notMem ℝ hP.isUnit hx
  have hcont : ContinuousOn Real.log ((c • ·) '' spectrum ℝ P) := by
    refine Real.continuousOn_log.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact smul_ne_zero hc.ne' (hsp x hx)
  rw [← cfc_smul_id (R := ℝ) c P, ← cfc_comp Real.log (c • ·) P]
  calc
    _ = cfc (fun z => Real.log c + Real.log z) P :=
      cfc_congr (Real.log_mul hc.ne' <| hsp · ·)
    _ = _ := by
      rw [cfc_const_add _ _ _ (Real.continuousOn_log.mono fun x hx => hsp x hx),
        Algebra.algebraMap_eq_smul_one]

/-- The trace of a Hermitian matrix is its (real) partition function. -/
theorem trace_eq_partition {P : Matrix n n 𝕜} (hP : P.IsHermitian) :
    P.trace = ((partition P : ℝ) : 𝕜) := by
  have h : P.trace = ((∑ i, hP.eigenvalues i : ℝ) : 𝕜) := by
    rw [hP.trace_eq_sum_eigenvalues]; push_cast; rfl
  rw [partition, h, RCLike.ofReal_re]

omit [DecidableEq n] in
theorem partition_pos {P : Matrix n n 𝕜} (hP : P.PosDef) [Nonempty n] :
    0 < partition P :=
  (RCLike.pos_iff.mp hP.trace_pos).1

/-- `⟨a·1 + L⟩_ρ = a·Tr ρ + ⟨L⟩_ρ` for a real scalar `a` and a normalised `ρ`. -/
theorem expect_smul_one_add {ρ : Matrix n n 𝕜} (hρtr : ρ.trace = 1) (a : ℝ)
    (L : Matrix n n 𝕜) :
    expect ρ (a • (1 : Matrix n n 𝕜) + L) = a + expect ρ L := by
  rw [expect, expect, mul_add, trace_add, map_add, mul_smul_comm, mul_one,
    trace_smul, hρtr, RCLike.smul_re, RCLike.one_re, mul_one]

/-- **The gap in the Gibbs variational principle is a relative entropy.**

`log Z - (⟨log P⟩_ρ + S(ρ)) = S(ρ ‖ P/Z)`, as an identity. -/
theorem gibbs_gap {ρ P : Matrix n n 𝕜} [Nonempty n] (hρ : ρ.IsHermitian)
    (hP : P.PosDef) (hρtr : ρ.trace = 1)
    (hσ : ((partition P)⁻¹ • P).IsHermitian) :
    Real.log (partition P) - (expect ρ (hP.1.cfc Real.log) + vnEntropy hρ)
      = relEntropy hρ hσ := by
  have hZ := partition_pos hP
  have hlog : hσ.cfc Real.log
      = Real.log (partition P)⁻¹ • (1 : Matrix n n 𝕜) + hP.1.cfc Real.log :=
    cfc_log_smul hP (inv_pos.mpr hZ) hσ
  have hexp : expect ρ (modHam hσ)
      = Real.log (partition P) - expect ρ (hP.1.cfc Real.log) := by
    rw [modHam, hlog, expect, mul_neg, trace_neg, map_neg, ← expect,
      expect_smul_one_add hρtr, Real.log_inv]
    ring
  rw [relEntropy, hexp]
  ring

/-- The Gibbs state `P / Z` is normalised. -/
theorem trace_gibbs {P : Matrix n n 𝕜} [Nonempty n] (hP : P.PosDef) :
    ((partition P)⁻¹ • P).trace = 1 := by
  have hZ := partition_pos hP
  rw [trace_smul, trace_eq_partition hP.1, RCLike.real_smul_eq_coe_mul,
    ← RCLike.ofReal_mul, inv_mul_cancel₀ hZ.ne', RCLike.ofReal_one]

/-- **The Gibbs variational principle.**

`⟨log P⟩_ρ + S(ρ) ≤ log Tr P` for every state `ρ`. -/
theorem gibbs_variational {ρ P : Matrix n n 𝕜} [Nonempty n] (hρ : ρ.PosSemidef)
    (hP : P.PosDef) (hρtr : ρ.trace = 1)
    (hσ : ((partition P)⁻¹ • P).PosDef) :
    expect ρ (hP.1.cfc Real.log) + vnEntropy hρ.1 ≤ Real.log (partition P) := by
  have hgap := gibbs_gap hρ.1 hP hρtr hσ.1
  have hpos := relEntropy_nonneg hρ hσ hρtr (trace_gibbs hP)
  linarith

/-- **The bound is attained at the Gibbs state**, so it is a supremum:
`log Tr P = max_ρ { ⟨log P⟩_ρ + S(ρ) }`. -/
theorem gibbs_attained {P : Matrix n n 𝕜} [Nonempty n] (hP : P.PosDef)
    (hσ : ((partition P)⁻¹ • P).IsHermitian) :
    expect ((partition P)⁻¹ • P) (hP.1.cfc Real.log) + vnEntropy hσ
      = Real.log (partition P) := by
  have hgap := gibbs_gap hσ hP (trace_gibbs hP) hσ
  rw [relEntropy_self] at hgap
  linarith

omit [DecidableEq n] in
/-- The Gibbs state is positive definite, so the hypothesis of
`gibbs_variational` is always satisfiable. -/
theorem posDef_gibbs {P : Matrix n n 𝕜} [Nonempty n] (hP : P.PosDef) :
    ((partition P)⁻¹ • P).PosDef :=
  hP.smul (inv_pos.mpr (partition_pos hP))

#print axioms trace_eq_partition
#print axioms partition_pos
#print axioms expect_smul_one_add
#print axioms gibbs_gap
#print axioms trace_gibbs
#print axioms gibbs_variational
#print axioms gibbs_attained
#print axioms posDef_gibbs
#print axioms cfc_log_smul

end AqftAbuse
