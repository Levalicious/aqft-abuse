/-
# Finster's entanglement entropy: what the definitions force

Section 6 of Finster's *A Notion of Entropy for Causal Fermion Systems*
localises the surface layer integral to a region `V`, observes it is additive
over disjoint regions, and defines

  `ℰ(V) := 𝒮(total) - 𝒮(V) - 𝒮(M ∖ V)`.

It then says: "it is not known whether the localized entropy has subadditivity
properties.  Likewise, it is unknown if the entanglement entropy is always
non-negative."

This file records three things the definitions already decide.

1. **The two open properties pull in opposite directions.**  Localising to the
   whole spacetime gives back the total, so subadditivity over `V`, `M ∖ V`
   says exactly `ℰ(V) ≤ 0`.  Both properties together force `ℰ = 0`.
   (`entanglement_nonpos_of_subadditive`.)  This is about his definition as
   stated, infima included, because it only uses `𝒮` as a set function.

2. **At a fixed configuration the sign is a covariance.**  Writing `X`, `Y` for
   the two regions' exponents, the integrand of `ℰ` before any infimum is
   `log (⨍ eˣ eʸ / (⨍ eˣ · ⨍ eʸ))`.  It is non-negative iff `eˣ` and `eʸ` are
   non-negatively correlated under the reference measure
   (`excess_nonneg_iff`), strictly negative when the regions cancel
   (`excess_cancel_neg`) and strictly positive when they agree
   (`excess_self_pos`).  So no argument of Jensen type can settle the sign.

3. **The localised entropy is not covered by his positivity proof.**  The
   zero-mean constraint is imposed on the total only.  Jensen then gives
   `log ⨍ eˣ ≥ ⨍ X` for a region, which can be negative (`cgf_const`); only
   the sum over a region and its complement is controlled
   (`cgf_add_cgf_nonneg`).

Scope.  Items 2 and 3 are statements about the functional at a fixed
configuration `(h, Ω̃')`, with `X`, `Y` arbitrary functions.  Whether the
cancelling or agreeing cases are realised by actual surface layer integrals,
and what the infima over configurations do to them, is **not** addressed.
-/

import AqftAbuse.FinsterJensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace AqftAbuse

open MeasureTheory Set Filter

/-! ## The tension, at the level of set functions -/

section SetFunction

variable {α : Type*}

/-- **Subadditivity makes the entanglement entropy non-positive.**

`S` is the localised entropy as a function of the region, with `S univ` the
total. -/
theorem entanglement_nonpos_of_subadditive {S : Set α → ℝ}
    (hsub : ∀ A B : Set α, Disjoint A B → S (A ∪ B) ≤ S A + S B) (V : Set α) :
    S univ - S V - S Vᶜ ≤ 0 := by
  have h := hsub V Vᶜ disjoint_compl_right
  rw [union_compl_self] at h
  linarith

/-- So subadditivity and non-negativity together force it to vanish. -/
theorem entanglement_eq_zero_of_subadditive_of_nonneg {S : Set α → ℝ}
    (hsub : ∀ A B : Set α, Disjoint A B → S (A ∪ B) ≤ S A + S B) (V : Set α)
    (hnn : 0 ≤ S univ - S V - S Vᶜ) : S univ - S V - S Vᶜ = 0 :=
  le_antisymm (entanglement_nonpos_of_subadditive hsub V) hnn

/-- **What survives an infimum.**  If at every configuration `c` the total
splits as `a c + b c + e c` with `e c ≥ 0`, then the infimum of the total is at
least the sum of the infima of the parts.

So pointwise non-negative covariance would give `ℰ ≥ 0` after minimising.  This
is a single unconstrained infimum; Finster's are nested, constrained and
followed by a `liminf`, which this does not model. -/
theorem iInf_add_iInf_le_of_excess_nonneg {ι : Type*} [Nonempty ι] (a b e : ι → ℝ)
    (ha : BddBelow (Set.range a)) (hb : BddBelow (Set.range b))
    (he : ∀ c, 0 ≤ e c) :
    (⨅ c, a c) + (⨅ c, b c) ≤ ⨅ c, (a c + b c + e c) :=
  le_ciInf fun c => by
    have h1 := ciInf_le ha c
    have h2 := ciInf_le hb c
    linarith [he c]

end SetFunction

/-! ## The fixed-configuration functional -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The cumulant generating functional `log ⨍ exp X dμ`. -/
noncomputable def cgf (μ : Measure α) (X : α → ℝ) : ℝ :=
  Real.log (⨍ x, Real.exp (X x) ∂μ)

theorem finsterEntropy_eq_cgf (β : ℝ) (γ : α → ℝ) :
    finsterEntropy μ β γ = cgf μ (fun x => β * γ x) := rfl

theorem average_exp_pos [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hX : Integrable (fun x => Real.exp (X x)) μ) :
    0 < ⨍ x, Real.exp (X x) ∂μ := by
  rw [average_eq, smul_eq_mul]
  exact mul_pos (inv_pos.mpr measureReal_univ_pos) (integral_exp_pos hX)

/-- Jensen for one region: `⨍ X ≤ log ⨍ exp X`, with no constraint on `X`. -/
theorem average_le_cgf [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hX : Integrable X μ) (hexp : Integrable (fun x => Real.exp (X x)) μ) :
    ⨍ x, X x ∂μ ≤ cgf μ X := by
  have hJ := convexOn_exp.map_average_le (μ := μ) (f := X)
    Real.continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    hX hexp
  exact (Real.le_log_iff_exp_le (average_exp_pos hexp)).mpr hJ

/-- A constant exponent has `cgf` equal to that constant — in particular
negative for a negative constant. -/
theorem cgf_const [IsFiniteMeasure μ] [NeZero μ] (c : ℝ) :
    cgf μ (fun _ => c) = c := by
  rw [cgf, average_const, Real.log_exp]

theorem average_add_eq [IsFiniteMeasure μ] {X Y : α → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    ⨍ x, (X x + Y x) ∂μ = ⨍ x, X x ∂μ + ⨍ x, Y x ∂μ := by
  rw [average_eq, average_eq, average_eq, integral_add hX hY, smul_add]

/-- **Only the sum is controlled.**  If the total exponent has zero mean then
the two regions' functionals sum to something non-negative, though neither
need be non-negative alone. -/
theorem cgf_add_cgf_nonneg [IsFiniteMeasure μ] [NeZero μ] {X Y : α → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hYe : Integrable (fun x => Real.exp (Y x)) μ)
    (h0 : ⨍ x, (X x + Y x) ∂μ = 0) :
    0 ≤ cgf μ X + cgf μ Y := by
  have h1 := average_le_cgf hX hXe
  have h2 := average_le_cgf hY hYe
  rw [average_add_eq hX hY] at h0
  linarith

/-! ## A region pushed into the future has non-positive entropy -/

/-- If a region's exponent is non-positive, so is its functional.

A localised surface layer integral is a past part minus a future part.  When
the infimum over past sets can place the whole region in the future, the
exponent is `≤ 0` and nothing in the definition stops the localised entropy
from being negative. -/
theorem cgf_nonpos_of_nonpos [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hXe : Integrable (fun x => Real.exp (X x)) μ) (h : ∀ x, X x ≤ 0) :
    cgf μ X ≤ 0 := by
  have hint : ∫ x, Real.exp (X x) ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
    integral_mono hXe (integrable_const 1) fun x => Real.exp_le_one_iff.mpr (h x)
  have hle : ⨍ x, Real.exp (X x) ∂μ ≤ ⨍ _x, (1 : ℝ) ∂μ := by
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr measureReal_nonneg)
  rw [average_const] at hle
  exact Real.log_nonpos (average_exp_pos hXe).le hle

/-- Strictly negative unless the exponent vanishes almost everywhere. -/
theorem cgf_neg_of_nonpos [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hXe : Integrable (fun x => Real.exp (X x)) μ) (h : ∀ x, X x ≤ 0)
    (hne : ¬ X =ᵐ[μ] 0) : cgf μ X < 0 := by
  refine lt_of_le_of_ne (cgf_nonpos_of_nonpos hXe h) fun h0 => hne ?_
  have hone : ⨍ x, Real.exp (X x) ∂μ = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (average_exp_pos hXe) h0
  have hm : (0 : ℝ) < μ.real univ := measureReal_univ_pos
  have hI : ∫ x, Real.exp (X x) ∂μ = μ.real univ := by
    rw [average_eq, smul_eq_mul] at hone
    field_simp at hone
    linarith
  have hzero : ∫ x, (1 - Real.exp (X x)) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hXe, hI, integral_const, smul_eq_mul, mul_one,
      sub_self]
  have hnn : 0 ≤ᵐ[μ] fun x => 1 - Real.exp (X x) :=
    Eventually.of_forall fun x => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (h x))
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hXe)).mp hzero
  exact hae.mono fun x hx => by
    have hx' : 1 - Real.exp (X x) = 0 := hx
    have : Real.exp (X x) = 1 := by linarith
    exact Real.exp_eq_one_iff (X x) |>.mp this

/-- **Non-negativity of `ℰ` can be an artefact.**  If the total is `≥ 0` while
both localised entropies are `≤ 0`, then `ℰ ≥ 0` — for no better reason than
that the pieces have the wrong sign. -/
theorem entanglement_nonneg_of_localized_nonpos {Stot SV SVc : ℝ}
    (ht : 0 ≤ Stot) (hV : SV ≤ 0) (hVc : SVc ≤ 0) : 0 ≤ Stot - SV - SVc := by
  linarith

/-- **The vacuum dilemma.**  Finster proves the total entropy vanishes in the
vacuum.  Then `ℰ(V) = -(𝒮(V) + 𝒮(M ∖ V))`, so `ℰ ≥ 0` together with
non-negative localised entropies forces all of them to vanish.  In the vacuum,
either `ℰ < 0`, or a localised entropy is negative, or everything is zero.

This uses only his theorem and his definition of `ℰ`; no model is involved. -/
theorem vacuum_dilemma {Stot SV SVc : ℝ} (hvac : Stot = 0)
    (hE : 0 ≤ Stot - SV - SVc) (hV : 0 ≤ SV) (hVc : 0 ≤ SVc) :
    SV = 0 ∧ SVc = 0 ∧ Stot - SV - SVc = 0 := by
  rw [hvac] at hE ⊢
  have h1 : SV = 0 := by linarith
  have h2 : SVc = 0 := by linarith
  exact ⟨h1, h2, by rw [h1, h2]; ring⟩

/-- The entanglement-shaped combination at a fixed configuration. -/
noncomputable def excess (μ : Measure α) (X Y : α → ℝ) : ℝ :=
  cgf μ (fun x => X x + Y x) - cgf μ X - cgf μ Y

/-- **Its sign is the sign of a covariance.** -/
theorem excess_nonneg_iff [IsFiniteMeasure μ] [NeZero μ] {X Y : α → ℝ}
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hYe : Integrable (fun x => Real.exp (Y x)) μ)
    (hXYe : Integrable (fun x => Real.exp (X x + Y x)) μ) :
    0 ≤ excess μ X Y ↔
      (⨍ x, Real.exp (X x) ∂μ) * (⨍ x, Real.exp (Y x) ∂μ)
        ≤ ⨍ x, Real.exp (X x + Y x) ∂μ := by
  have hA := average_exp_pos hXe
  have hB := average_exp_pos hYe
  have hC := average_exp_pos hXYe
  rw [← Real.log_le_log_iff (mul_pos hA hB) hC, Real.log_mul hA.ne' hB.ne', excess,
    cgf, cgf, cgf]
  constructor <;> intro h <;> linarith

theorem excess_neg_iff [IsFiniteMeasure μ] [NeZero μ] {X Y : α → ℝ}
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hYe : Integrable (fun x => Real.exp (Y x)) μ)
    (hXYe : Integrable (fun x => Real.exp (X x + Y x)) μ) :
    excess μ X Y < 0 ↔
      ⨍ x, Real.exp (X x + Y x) ∂μ
        < (⨍ x, Real.exp (X x) ∂μ) * (⨍ x, Real.exp (Y x) ∂μ) := by
  rw [← not_le, excess_nonneg_iff hXe hYe hXYe, not_le]

/-! ## The constraint cannot matter -/

/-- Shifting the exponent by a constant shifts the functional by it. -/
theorem cgf_add_const [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hXe : Integrable (fun x => Real.exp (X x)) μ) (c : ℝ) :
    cgf μ (fun x => X x + c) = cgf μ X + c := by
  have hpos := average_exp_pos hXe
  have hfun : (fun x => Real.exp (X x + c)) = fun x => Real.exp (X x) * Real.exp c := by
    funext x; rw [Real.exp_add]
  have havg : ⨍ x, Real.exp (X x) * Real.exp c ∂μ
      = (⨍ x, Real.exp (X x) ∂μ) * Real.exp c := by
    rw [average_eq, average_eq, integral_mul_const, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [cgf, cgf, hfun, havg, Real.log_mul hpos.ne' (Real.exp_pos c).ne', Real.log_exp]

/-- **The entanglement-shaped quantity is blind to constant shifts** of either
region's exponent.  So the zero-mean (admissibility) constraint, which only
fixes such a constant, cannot affect its sign. -/
theorem excess_add_const [IsFiniteMeasure μ] [NeZero μ] {X Y : α → ℝ}
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hYe : Integrable (fun x => Real.exp (Y x)) μ)
    (hXYe : Integrable (fun x => Real.exp (X x + Y x)) μ) (a b : ℝ) :
    excess μ (fun x => X x + a) (fun x => Y x + b) = excess μ X Y := by
  have hsum : (fun x => X x + a + (Y x + b)) = fun x => X x + Y x + (a + b) := by
    funext x; ring
  rw [excess, excess, hsum, cgf_add_const hXYe, cgf_add_const hXe, cgf_add_const hYe]
  ring

/-- Strict Jensen for one region. -/
theorem average_lt_cgf [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hX : Integrable X μ) (hexp : Integrable (fun x => Real.exp (X x)) μ)
    (hne : ¬ X =ᵐ[μ] Function.const α (⨍ x, X x ∂μ)) :
    ⨍ x, X x ∂μ < cgf μ X := by
  rcases strictConvexOn_exp.ae_eq_const_or_map_average_lt (μ := μ) (f := X)
      Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hX hexp with hc | hlt
  · exact absurd hc hne
  · exact (Real.lt_log_iff_exp_lt (average_exp_pos hexp)).mpr hlt

/-! ## Both signs occur -/

/-- When the two regions cancel, the combination is minus the sum of two
Finster entropies. -/
theorem excess_cancel [IsFiniteMeasure μ] [NeZero μ] (X : α → ℝ) :
    excess μ X (fun x => -X x)
      = -(finsterEntropy μ 1 X + finsterEntropy μ (-1) X) := by
  have htot : cgf μ (fun x => X x + -X x) = 0 := by
    simp only [add_neg_cancel]
    rw [cgf_const]
  have h1 : cgf μ X = finsterEntropy μ 1 X := by
    simp only [finsterEntropy, cgf, one_mul]
  have h2 : cgf μ (fun x => -X x) = finsterEntropy μ (-1) X := by
    simp only [finsterEntropy, cgf, neg_one_mul]
  rw [excess, htot, h1, h2]
  ring

/-- **A strictly negative case.**  Two regions whose exponents cancel, with
the admissibility constraint satisfied (the total is zero), give a strictly
negative entanglement-shaped value unless `X` is trivial. -/
theorem excess_cancel_neg [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hX : Integrable X μ)
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hXe' : Integrable (fun x => Real.exp (-X x)) μ)
    (h0 : ⨍ x, X x ∂μ = 0) (hne : ¬ X =ᵐ[μ] 0) :
    excess μ X (fun x => -X x) < 0 := by
  have hp1 : 0 < finsterEntropy μ 1 X :=
    finsterEntropy_pos one_ne_zero hX (by simpa only [one_mul] using hXe) h0 hne
  have hp2 : 0 < finsterEntropy μ (-1) X :=
    finsterEntropy_pos (neg_ne_zero.mpr one_ne_zero) hX
      (by simpa only [neg_one_mul] using hXe') h0 hne
  rw [excess_cancel]
  linarith

/-- **Cancelling regions, with no constraint at all.**  If `Y = -X` and `X` is
not almost everywhere constant, the value is strictly negative. -/
theorem excess_cancel_neg' [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hX : Integrable X μ)
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hXe' : Integrable (fun x => Real.exp (-X x)) μ)
    (hne : ¬ X =ᵐ[μ] Function.const α (⨍ x, X x ∂μ)) :
    excess μ X (fun x => -X x) < 0 := by
  have htot : cgf μ (fun x => X x + -X x) = 0 := by
    simp only [add_neg_cancel]
    rw [cgf_const]
  have h1 := average_lt_cgf hX hXe hne
  have h2 := average_le_cgf (X := fun x => -X x) hX.neg hXe'
  rw [average_neg] at h2
  rw [excess, htot]
  linarith

/-- **Regions whose exponents sum to a constant.**  If `X + Y` is constant and
`X` is not almost everywhere constant, the value is strictly negative.

This is the situation on a generically timelike minimiser of the causal
action: there the total surface layer integral does not depend on the unitary
at all, so any region and its complement satisfy the hypothesis. -/
theorem excess_neg_of_add_eq_const [IsFiniteMeasure μ] [NeZero μ] {X Y : α → ℝ} {c : ℝ}
    (hsum : ∀ x, X x + Y x = c)
    (hX : Integrable X μ)
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hXe' : Integrable (fun x => Real.exp (-X x)) μ)
    (hne : ¬ X =ᵐ[μ] Function.const α (⨍ x, X x ∂μ)) :
    excess μ X Y < 0 := by
  have hY : Y = fun x => -X x + c := by
    funext x; linarith [hsum x]
  have hconst : Integrable (fun x => Real.exp (X x + -X x)) μ := by
    simp only [add_neg_cancel, Real.exp_zero]
    exact integrable_const 1
  have hshift := excess_add_const hXe hXe' hconst 0 c
  simp only [add_zero] at hshift
  rw [hY, hshift]
  exact excess_cancel_neg' hX hXe hXe' hne

/-- When the two regions agree, the combination is non-negative. -/
theorem excess_self_nonneg [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hXXe : Integrable (fun x => Real.exp (X x + X x)) μ) :
    0 ≤ excess μ X X := by
  rw [excess_nonneg_iff hXe hXe hXXe]
  have hsq : (fun x => Real.exp (X x + X x)) = fun x => Real.exp (X x) ^ 2 := by
    funext x; rw [Real.exp_add, sq]
  have hJ := (even_two.convexOn_pow (𝕜 := ℝ)).map_average_le (μ := μ)
    (f := fun x => Real.exp (X x)) (continuous_pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hXe (by
      have := hXXe; rw [hsq] at this; exact this)
  rw [hsq, ← sq]
  exact hJ

/-- **A strictly positive case**: two agreeing regions with a non-constant
exponent. -/
theorem excess_self_pos [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ}
    (hXe : Integrable (fun x => Real.exp (X x)) μ)
    (hXXe : Integrable (fun x => Real.exp (X x + X x)) μ)
    (hne : ¬ (fun x => Real.exp (X x))
        =ᵐ[μ] Function.const α (⨍ x, Real.exp (X x) ∂μ)) :
    0 < excess μ X X := by
  have hsq : (fun x => Real.exp (X x + X x)) = fun x => Real.exp (X x) ^ 2 := by
    funext x; rw [Real.exp_add, sq]
  have hA := average_exp_pos hXe
  have hC := average_exp_pos hXXe
  rcases (even_two.strictConvexOn_pow (two_ne_zero)).ae_eq_const_or_map_average_lt
      (μ := μ) (f := fun x => Real.exp (X x)) (continuous_pow 2).continuousOn
      isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hXe (by
        have := hXXe; rw [hsq] at this; exact this) with hc | hlt
  · exact absurd hc hne
  · have hlt' : (⨍ x, Real.exp (X x) ∂μ) * (⨍ x, Real.exp (X x) ∂μ)
        < ⨍ x, Real.exp (X x + X x) ∂μ := by
      rw [hsq, ← sq]; exact hlt
    have hlog := Real.log_lt_log (mul_pos hA hA) hlt'
    rw [Real.log_mul hA.ne' hA.ne'] at hlog
    rw [excess, cgf, cgf]
    linarith

#print axioms entanglement_nonpos_of_subadditive
#print axioms entanglement_eq_zero_of_subadditive_of_nonneg
#print axioms iInf_add_iInf_le_of_excess_nonneg
#print axioms finsterEntropy_eq_cgf
#print axioms average_exp_pos
#print axioms average_le_cgf
#print axioms cgf_const
#print axioms average_add_eq
#print axioms cgf_add_cgf_nonneg
#print axioms cgf_nonpos_of_nonpos
#print axioms cgf_neg_of_nonpos
#print axioms entanglement_nonneg_of_localized_nonpos
#print axioms vacuum_dilemma
#print axioms excess_nonneg_iff
#print axioms excess_neg_iff
#print axioms cgf_add_const
#print axioms excess_add_const
#print axioms average_lt_cgf
#print axioms excess_cancel_neg'
#print axioms excess_neg_of_add_eq_const
#print axioms excess_cancel
#print axioms excess_cancel_neg
#print axioms excess_self_nonneg
#print axioms excess_self_pos

end AqftAbuse
