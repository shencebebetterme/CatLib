/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:55:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SquareTwistCharacters

/-! # Four twists and vanishing cubic invariants

No weak-integrality assumption is needed. The quartic is even. Its
middle coefficient either vanishes, or determines a line missing the
origin through the squared twists. The latter forces weak integrality
by the generalized second indicators, then contradicts parity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private theorem even_line {a b c t x : ℂ}
    (root : x = a ∨ x = b ∨ x = c ∨ x = t)
    (unit : x * conj x = 1) (s : a+b+c+t = 0) (r : a*b*c+a*b*t+a*c*t+b*c*t = 0) :
    x ^ 2 + a*b*c*t * conj (x ^ 2) = -(a*b + a*c + a*t + b*c + b*t + c*t) := by
  have vanish : (x-a)*(x-b)*(x-c)*(x-t) = 0 := by rcases root with e|e|e|e <;> simp [e]
  have inv : x ^ 2 * conj (x ^ 2) = 1 := by rw [map_pow,← mul_pow,unit,one_pow]
  apply (mul_right_inj' (pow_ne_zero 2 (left_ne_zero_of_mul (unit.trans_ne one_ne_zero)))).mp
  linear_combination vanish + x^3*s + x*r + a*b*c*t*inv

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => (∑ j : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep j) ^ 2)

/-- A failure with four twists but no cubic invariant forces integrality
of the entire fusion category and the exact fourth-root spectrum. -/
theorem integral_four_of_no_cubic (i : SimpleClass C) (e : i.rep ≅ i.repᘁ)
    (gen : IsTensorGenerator i.rep)
    (none : ∀ f : 𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3, f = 0)
    (count : (spectrum p hs i).card = 4)
    (fail : ¬ IsIntegral ℤ (D / pivotalDimension ℂ p i.rep)) :
    IsIntegralFusion (C := C) ℂ ∧ ∀ z ∈ spectrum p hs i, z ^ 4 = 1 := by
  have nonunit : ¬ IsIntegral ℤ (1 / pivotalDimension ℂ p i.rep) := by
    intro h
    apply fail
    have di : IsIntegral ℤ (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) :=
      (sphericalDimensionInteger p).property
    simpa only [← mul_div_assoc,mul_one] using di.mul h
  have unit : i ≠ fusionUnitClass ℂ := by
    intro eq
    have d : pivotalDimension ℂ p i.rep = 1 := by
      rw [eq]
      exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
        (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
    exact nonunit (by rw [d,div_one]; exact isIntegral_one)
  obtain ⟨a,b,c,t,_,_,_,_,_,_,val⟩ := Finset.card_eq_four.mp count
  have cover : ∀ z ∈ spectrum p hs i, z = a ∨ z = b ∨ z = c ∨ z = t := by simp [val]
  have ha : a ∈ spectrum p hs i := by simp [val]
  have hb : b ∈ spectrum p hs i := by simp [val]
  have hc : c ∈ spectrum p hs i := by simp [val]
  have ht : t ∈ spectrum p hs i := by simp [val]
  have h := induction_moments p hs i unit
  have circle {x : ℂ} (hx : x ∈ spectrum p hs i) : x * conj x = 1 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,hn,pow⟩ := (h.torsion j).exists_pow_eq_one
    rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one pow hn.ne',Complex.ofReal_one,one_pow]
  have sign := secondIndicator_selfDual p i.rep e
  have support (j : SimpleClass (Center C)) (hj : (restrictionCoeff ℂ (Center.forget C) i j : ℂ) *
      pivotalDimension ℂ p j.rep.1 ≠ 0) :
      let z := twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) j
      z = a ∨ z = b ∨ z = c ∨ z = t := by
    apply cover
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro zero
    exact hj (by simp [zero])
  have rel := h.third_relation support (third_moment_zero p hs i none)
  have dual : a*b*c+a*b*t+a*c*t+b*c*t = a*b*c*t * conj (a+b+c+t) := by
    simp only [map_add]
    linear_combination -b*c*t*(circle ha) - a*c*t*(circle hb) - a*b*t*(circle hc) - a*b*c*(circle ht)
  have prodUnit : a*b*c*t * conj (a*b*c*t) = 1 := by
    simp only [map_mul]
    rw [show a*b*c*t * (conj a*conj b*conj c*conj t) =
      (a*conj a)*(b*conj b)*(c*conj c)*(t*conj t) by ring,circle ha,circle hb,circle hc,circle ht]
    norm_num
  obtain ⟨s,r⟩ := TwistMoments.even_coefficients rel dual prodUnit
    (sphericalDimension_real p hs _) sign nonunit
  have mid := h.four a b c t support sign (by simp only [map_sum,map_pow,sphericalDimension_real p hs])
  have prod : a*b*c*t = -1 := by
    by_cases zero : -(a*b + a*c + a*t + b*c + b*t + c*t) = 0
    · rw [zero,zero_mul] at mid
      rcases sign with pos|neg
      · rw [pos,mul_one] at mid
        linear_combination mid
      · rw [neg,mul_neg_one] at mid
        linear_combination -mid
    have weak := weak_of_second_line p hs i gen zero
      (fun z hz => even_line (cover z hz) (circle hz) s r) (by
        rcases sign with pos|neg
        · exact Or.inl (by simpa only [pos,mul_one] using mid)
        · exact Or.inr (by rw [neg,mul_neg_one] at mid; linear_combination -mid))
    exact (four_test_of_failure p hs i e fail).product p hs weak unit e ha hb hc ht cover
  have roots := fourth_roots_of_no_cubic p hs i e unit nonunit none ha hb hc ht cover prod
  exact ⟨integral_of_local_quadratic p hs i gen (by decide : 2 < 4) (by decide) roots,roots⟩

theorem of_nonintegral_four (i : SimpleClass C) (e : i.rep ≅ i.repᘁ)
    (gen : IsTensorGenerator i.rep)
    (none : ∀ f : 𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3, f = 0)
    (count : (spectrum p hs i).card = 4)
    (nonint : ¬ IsIntegralFusion (C := C) ℂ) :
    IsIntegral ℤ (D / pivotalDimension ℂ p i.rep) := by
  by_contra fail
  exact nonint (integral_four_of_no_cubic p hs i e gen none count fail).1

end CatLib.Frobenius.Tower
