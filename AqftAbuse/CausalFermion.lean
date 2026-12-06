/-
# The causal Lagrangian in spin dimension one

A causal fermion system of spin dimension `n` has points `x, y` that are
finite-rank symmetric operators with at most `n` positive and `n` negative
eigenvalues, and the `κ`-Lagrangian is built from the `2n` eigenvalues
`λ₁, …, λ₂ₙ` of the (generally non-symmetric) product `xy`:

  `ℒ = (1/4n) Σᵢⱼ (|λᵢ| - |λⱼ|)² + κ (Σⱼ |λⱼ|)²`.

For `n = 1` the double sum counts the pair twice, so

  `ℒ = ½ (|λ₁| - |λ₂|)² + κ (|λ₁| + |λ₂|)²`.

The eigenvalues of `xy` are complex in general, but their sum (the trace) is
real and their product (a product of two real determinants) is real and
non-negative when `x`, `y` lie on the same orbit.  This file shows that the
Lagrangian is then a function of the trace `t` and determinant `d` alone:

  `ℒ = ½ max (t² - 4d) 0 + κ max t² (4d)`.

The two branches are the causal dichotomy.  `t² > 4d`: real eigenvalues of
different modulus, the pair is **timelike** and the first term is switched on.
`t² ≤ 4d`: a complex-conjugate pair of equal modulus, the pair is
**spacelike** and only the `κ` term survives.  No eigenvalue computation is
needed to evaluate `ℒ`, which is what makes the smallest systems computable.
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace AqftAbuse

/-- The `κ`-Lagrangian for spin dimension one, as a function of the two
eigenvalues of `xy`. -/
noncomputable def lagrangianN1 (κ : ℝ) (l₁ l₂ : ℂ) : ℝ :=
  (1 / 2) * (‖l₁‖ - ‖l₂‖) ^ 2 + κ * (‖l₁‖ + ‖l₂‖) ^ 2

/-- Symmetric in the two eigenvalues, so it is a function of the unordered
spectrum. -/
theorem lagrangianN1_comm (κ : ℝ) (l₁ l₂ : ℂ) :
    lagrangianN1 κ l₁ l₂ = lagrangianN1 κ l₂ l₁ := by
  rw [lagrangianN1, lagrangianN1]; ring

/-- Two complex numbers with real sum and real non-negative product are either
both real or complex conjugates. -/
theorem real_or_conj_of_sum_prod {l₁ l₂ : ℂ} {t d : ℝ}
    (hsum : l₁ + l₂ = (t : ℂ)) (hprod : l₁ * l₂ = (d : ℂ)) :
    (l₁.im = 0 ∧ l₂.im = 0) ∨ (l₂.re = l₁.re ∧ l₂.im = -l₁.im) := by
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  have hpim := congrArg Complex.im hprod
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im] at hre him hpim
  have he : l₂.im = -l₁.im := by linarith
  rw [he] at hpim
  have hfac : l₁.im * (l₂.re - l₁.re) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · left; exact ⟨h, by rw [he, h, neg_zero]⟩
  · right; exact ⟨by linarith, he⟩

/-- **The Lagrangian depends only on trace and determinant.** -/
theorem lagrangianN1_eq (κ : ℝ) {l₁ l₂ : ℂ} {t d : ℝ}
    (hsum : l₁ + l₂ = (t : ℂ)) (hprod : l₁ * l₂ = (d : ℂ)) (hd : 0 ≤ d) :
    lagrangianN1 κ l₁ l₂
      = (1 / 2) * max (t ^ 2 - 4 * d) 0 + κ * max (t ^ 2) (4 * d) := by
  have hnd : ‖l₁‖ * ‖l₂‖ = d := by
    rw [← norm_mul, hprod, Complex.norm_real, Real.norm_of_nonneg hd]
  have h1 : ‖l₁‖ ^ 2 = l₁.re ^ 2 + l₁.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖l₂‖ ^ 2 = l₂.re ^ 2 + l₂.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre := congrArg Complex.re hsum
  have hpre := congrArg Complex.re hprod
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re] at hre hpre
  have hexp : lagrangianN1 κ l₁ l₂
      = (1 / 2) * (‖l₁‖ ^ 2 + ‖l₂‖ ^ 2 - 2 * d) + κ * (‖l₁‖ ^ 2 + ‖l₂‖ ^ 2 + 2 * d) := by
    rw [lagrangianN1, ← hnd]; ring
  rw [hexp, h1, h2]
  rcases real_or_conj_of_sum_prod hsum hprod with ⟨hi1, hi2⟩ | ⟨hr, hi⟩
  · -- both real: timelike or boundary
    rw [hi1, hi2] at hpre ⊢
    have hdisc : t ^ 2 - 4 * d = (l₁.re - l₂.re) ^ 2 := by
      rw [← hre]; nlinarith
    have hnn : 0 ≤ t ^ 2 - 4 * d := by rw [hdisc]; positivity
    have hd2 : d = l₁.re * l₂.re := by rw [← hpre]; ring
    rw [max_eq_left hnn, max_eq_left (by linarith), ← hre, hd2]
    ring
  · -- complex conjugates: spacelike
    rw [hr, hi] at hpre ⊢
    have hd' : d = l₁.re ^ 2 + l₁.im ^ 2 := by rw [← hpre]; ring
    have ht : t = 2 * l₁.re := by rw [← hre, hr]; ring
    have hnp : t ^ 2 - 4 * d ≤ 0 := by rw [ht, hd']; nlinarith [sq_nonneg l₁.im]
    rw [max_eq_right hnp, max_eq_right (by linarith)]
    rw [hd']
    ring

/-- **Timelike pairs**: `t² > 4d` switches on the first term. -/
theorem lagrangianN1_timelike (κ : ℝ) {l₁ l₂ : ℂ} {t d : ℝ}
    (hsum : l₁ + l₂ = (t : ℂ)) (hprod : l₁ * l₂ = (d : ℂ)) (hd : 0 ≤ d)
    (h : 4 * d ≤ t ^ 2) :
    lagrangianN1 κ l₁ l₂ = (1 / 2) * (t ^ 2 - 4 * d) + κ * t ^ 2 := by
  rw [lagrangianN1_eq κ hsum hprod hd, max_eq_left (by linarith), max_eq_left h]

/-- **Spacelike pairs**: `t² ≤ 4d` leaves only the `κ` term, and it no longer
depends on `t` — spacelike separated points do not see each other's
position. -/
theorem lagrangianN1_spacelike (κ : ℝ) {l₁ l₂ : ℂ} {t d : ℝ}
    (hsum : l₁ + l₂ = (t : ℂ)) (hprod : l₁ * l₂ = (d : ℂ)) (hd : 0 ≤ d)
    (h : t ^ 2 ≤ 4 * d) :
    lagrangianN1 κ l₁ l₂ = 4 * κ * d := by
  rw [lagrangianN1_eq κ hsum hprod hd, max_eq_right (by linarith), max_eq_right h]
  ring

#print axioms lagrangianN1_comm
#print axioms real_or_conj_of_sum_prod
#print axioms lagrangianN1_eq
#print axioms lagrangianN1_timelike
#print axioms lagrangianN1_spacelike

end AqftAbuse
