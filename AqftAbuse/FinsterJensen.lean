/-
# Finster's entropy is non-negative, and vanishes only on constants

Finster, *A Notion of Entropy for Causal Fermion Systems* (arXiv:2103.14980),
defines for a vacuum/interacting pair

  `𝒮(h, Ω̃') = log ⨍_{𝒢} exp (β γ(𝒰)) dμ(𝒰)`

where `⨍` is the normalised integral over a group of unitaries `𝒢` with its
Haar measure, `γ` is the nonlinear surface layer integral, `β` a real
parameter, and a constraint imposes `⨍ γ dμ = 0`.  He then states that by
Jensen's inequality and convexity of the exponential the expression is
non-negative, and zero iff the integrand is constant for almost all `𝒰`.

This file proves exactly that claim, and nothing about causal fermion systems
beyond it.  `γ` is an arbitrary integrable function and `μ` an arbitrary
finite non-zero measure; the surface layer integral, the group, and the
measurability and integrability of `γ` on it are **hypotheses here, not
constructions**.  Normalised Haar measure on a compact group is one instance.

It is the same step as `PositivityChain.kl_nonneg` and
`RelativeEntropy.umegaki_nonneg`: convexity, applied against a reference
measure.  Here the reference is named explicitly — it is `μ`.
-/

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Average

namespace AqftAbuse

open MeasureTheory Set Filter

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Finster's log-exponential functional** `log ⨍ exp (β γ) dμ`. -/
noncomputable def finsterEntropy (μ : Measure α) (β : ℝ) (γ : α → ℝ) : ℝ :=
  Real.log (⨍ x, Real.exp (β * γ x) ∂μ)

/-- The constraint propagates to the exponent: `⨍ β γ = 0`. -/
theorem average_const_mul_eq_zero {γ : α → ℝ} (β : ℝ)
    (h0 : ⨍ x, γ x ∂μ = 0) : ⨍ x, β * γ x ∂μ = 0 := by
  rw [average_eq] at h0 ⊢
  rw [integral_const_mul, smul_eq_mul, mul_left_comm, ← smul_eq_mul (a := _⁻¹), h0,
    mul_zero]

/-- Jensen: the averaged exponential is at least `1`. -/
theorem one_le_average_exp [IsFiniteMeasure μ] [NeZero μ] {γ : α → ℝ} (β : ℝ)
    (hγ : Integrable γ μ) (hexp : Integrable (fun x => Real.exp (β * γ x)) μ)
    (h0 : ⨍ x, γ x ∂μ = 0) :
    1 ≤ ⨍ x, Real.exp (β * γ x) ∂μ := by
  have hJ := convexOn_exp.map_average_le (μ := μ) (f := fun x => β * γ x)
    Real.continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    (hγ.const_mul β) hexp
  rw [average_const_mul_eq_zero β h0, Real.exp_zero] at hJ
  exact hJ

/-- **Finster's entropy is non-negative.** -/
theorem finsterEntropy_nonneg [IsFiniteMeasure μ] [NeZero μ] {γ : α → ℝ} (β : ℝ)
    (hγ : Integrable γ μ) (hexp : Integrable (fun x => Real.exp (β * γ x)) μ)
    (h0 : ⨍ x, γ x ∂μ = 0) :
    0 ≤ finsterEntropy μ β γ :=
  Real.log_nonneg (one_le_average_exp β hγ hexp h0)

/-- **It vanishes iff the exponent is almost everywhere zero** — that is, iff
the integrand is a.e. constant, the constant being forced by the constraint. -/
theorem finsterEntropy_eq_zero_iff [IsFiniteMeasure μ] [NeZero μ] {γ : α → ℝ} (β : ℝ)
    (hγ : Integrable γ μ) (hexp : Integrable (fun x => Real.exp (β * γ x)) μ)
    (h0 : ⨍ x, γ x ∂μ = 0) :
    finsterEntropy μ β γ = 0 ↔ (fun x => β * γ x) =ᵐ[μ] 0 := by
  have hge := one_le_average_exp β hγ hexp h0
  constructor
  · intro h
    have hone : ⨍ x, Real.exp (β * γ x) ∂μ = 1 :=
      Real.eq_one_of_pos_of_log_eq_zero (lt_of_lt_of_le one_pos hge) h
    rcases strictConvexOn_exp.ae_eq_const_or_map_average_lt (μ := μ)
        (f := fun x => β * γ x) Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => mem_univ _) (hγ.const_mul β) hexp with hc | hlt
    · rw [average_const_mul_eq_zero β h0] at hc
      exact hc
    · rw [average_const_mul_eq_zero β h0, Real.exp_zero, hone] at hlt
      exact absurd hlt (lt_irrefl _)
  · intro h
    have hcongr : ⨍ x, Real.exp (β * γ x) ∂μ = ⨍ _x, (1 : ℝ) ∂μ :=
      average_congr (h.mono fun x hx => by
        have hx' : β * γ x = 0 := hx
        simp only [hx', Real.exp_zero])
    rw [finsterEntropy, hcongr, average_const, Real.log_one]

/-- For `β ≠ 0`: zero entropy iff `γ` itself vanishes almost everywhere. -/
theorem finsterEntropy_eq_zero_iff_of_ne [IsFiniteMeasure μ] [NeZero μ] {γ : α → ℝ}
    {β : ℝ} (hβ : β ≠ 0)
    (hγ : Integrable γ μ) (hexp : Integrable (fun x => Real.exp (β * γ x)) μ)
    (h0 : ⨍ x, γ x ∂μ = 0) :
    finsterEntropy μ β γ = 0 ↔ γ =ᵐ[μ] 0 := by
  rw [finsterEntropy_eq_zero_iff β hγ hexp h0]
  constructor
  · intro h
    exact h.mono fun x hx => (mul_eq_zero.mp hx).resolve_left hβ
  · intro h
    exact h.mono fun x hx => by
      have hx' : γ x = 0 := hx
      show β * γ x = 0
      rw [hx', mul_zero]

/-- Strict positivity otherwise: a non-trivial `γ` has positive entropy. -/
theorem finsterEntropy_pos [IsFiniteMeasure μ] [NeZero μ] {γ : α → ℝ} {β : ℝ}
    (hβ : β ≠ 0)
    (hγ : Integrable γ μ) (hexp : Integrable (fun x => Real.exp (β * γ x)) μ)
    (h0 : ⨍ x, γ x ∂μ = 0) (hne : ¬ γ =ᵐ[μ] 0) :
    0 < finsterEntropy μ β γ :=
  lt_of_le_of_ne (finsterEntropy_nonneg β hγ hexp h0) fun h =>
    hne ((finsterEntropy_eq_zero_iff_of_ne hβ hγ hexp h0).mp h.symm)

#print axioms average_const_mul_eq_zero
#print axioms one_le_average_exp
#print axioms finsterEntropy_nonneg
#print axioms finsterEntropy_eq_zero_iff
#print axioms finsterEntropy_eq_zero_iff_of_ne
#print axioms finsterEntropy_pos

end AqftAbuse
