module

public import papers.MoritaClassification.RankTen.Equations
public import CatLib.FusionCategory.Symmetric.Separability
public import Mathlib.NumberTheory.Real.GoldenRatio

/-! # The normalized rank-ten algebra equations and separability

Theorem 9.1 of He, Liu and Palcoux. The path equations are the output of
the path enumeration, with both scalar channels normalized to one. We
prove their exact solution set and the signed-contraction argument for
a perfect associative form on a connected algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen
open CategoryTheory MonoidalCategory MonObj FrobeniusPairing
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K]

/-- All 126 equations hold exactly for the displayed coefficients up to the
independent choices of a square root of one and a square root of `p`. -/
theorem associative_iff {p : K} (hp : p^2 - p - 1 = 0) (x : Channels K) :
    Associative p x ↔ ∃ c d, c^2 = 1 ∧ d^2 = p ∧ x = solution p c d := by
  constructor
  · intro a
    have r := a.relations hp
    have hc := sub_eq_zero.mp r.rel0
    have dg := sub_eq_zero.mp r.rel1
    have ed := (sub_eq_zero.mp r.rel2).trans dg.symm
    have hd : x.d ^ 2 = p := by rw [← ed]; linear_combination r.rel3
    have nz : x.d ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide)] at hd
      rw [← hd] at hp
      simp at hp
    refine ⟨x.c, x.d, hc, hd, ?_⟩
    have scale (z : K) (hz : -p + x.c*z = 0) : z = x.c*p := by
      linear_combination x.c * hz - z * hc
    ext
    · rfl
    · rfl
    · exact ed
    · exact scale _ r.rel4
    · exact dg.symm
    · exact scale _ r.rel5
    · change x.j = x.d * (p - 2)
      apply mul_left_cancel₀ nz
      linear_combination r.rel7 - (p-2) * hd - hp
    · change x.k = x.d
      apply mul_left_cancel₀ nz
      linear_combination r.rel8 - hd
    · exact scale _ r.rel6
    · change x.m = -x.d
      apply mul_left_cancel₀ nz
      linear_combination r.rel9 + hd
  · rintro ⟨c,d,hc,hd,rfl⟩
    exact solution_associative hp (sub_eq_zero.mpr hc) (sub_eq_zero.mpr hd)

/-- Over the complex numbers the two signs parametrize the entire normalized
solution set. The choice `c = 1`, `d = √φ` is the right-hand table in §9. -/
theorem theorem9_1_channels (x : Channels ℂ) :
    Associative (φ : ℂ) x ↔
      ∃ c d : ℂ, (c = 1 ∨ c = -1) ∧
        (d = (Real.sqrt φ : ℂ) ∨ d = -(Real.sqrt φ : ℂ)) ∧ x = solution (φ : ℂ) c d := by
  have hp : (φ : ℂ)^2 - φ - 1 = 0 := by
    exact_mod_cast (show φ^2 - φ - 1 = 0 by rw [Real.goldenRatio_sq]; ring)
  have hd : (Real.sqrt φ : ℂ)^2 = φ := by exact_mod_cast Real.sq_sqrt Real.goldenRatio_pos.le
  rw [associative_iff hp]
  simp_rw [← sq_eq_sq_iff_eq_or_eq_neg, one_pow, hd]

theorem signed_dimension_ne_zero (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    1 + s * φ^4 + t * φ^5 ≠ 0 := by
  have gap : 1 + φ^4 < φ^5 := by
    have gt : 1 < φ^3 := one_lt_pow₀ Real.one_lt_goldenRatio (by decide)
    linarith [show φ ^ 5 - φ ^ 4 = φ ^ 3 from Real.goldenRatio_pow_sub_goldenRatio_pow 3]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    intro h <;> linarith [pow_pos Real.goldenRatio_pos 4]

/-- In a connected algebra, the perfect form with the signed pivotal
contraction of §9 gives a bimodule section of multiplication. -/
theorem separable_of_contraction {C : Type*} [Category* C] [FusionCategory ℂ C]
    (A : C) [MonObj A] (conn : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    [ExactPairing A A] (f : A ⟶ 𝟙_ C) (cap : ε_ A A = μ[A] ≫ f)
    (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (value : η_ A A ≫ ε_ A A = ((1 + s * φ^4 + t * φ^5 : ℝ) : ℂ) • 𝟙 (𝟙_ C)) :
    IsSeparableAlgebraObject A := by
  apply separable_of_connected_comultiplication ℂ (Mon.mk A) conn (comul A)
    (comul_bimodule f cap)
  intro zero
  change comul A ≫ μ[A] = 0 at zero
  rw [cap, ← unit_comul, Category.assoc, ← Category.assoc (comul A),
    zero, Limits.zero_comp, Limits.comp_zero] at value
  let := FusionCategory.simpleUnit (C := C) ℂ
  exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr (signed_dimension_ne_zero s t hs ht))
    (id_nonzero (𝟙_ C))) value.symm

end CatLib.MoritaClassification.RankTen
