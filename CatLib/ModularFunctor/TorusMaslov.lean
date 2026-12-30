/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:54:02 +08:00
-/
module

public import CatLib.Modular.GroupPresentation
public import Mathlib.GroupTheory.GroupExtension.Basic

/-! # The integer weight of a torus move

With the horizontal meridian as reference Lagrangian, take the sign
of the product of the three oriented determinants of the meridians
before, between and after two moves. We use the convention giving
weight one to the triple for `ST, ST`. The four-line identity below
also treats coincidences of Lagrangians.
-/

@[expose] public section
namespace CatLib.ModularFunctor
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
local notation "Γ" => SL(2, ℤ)

namespace TorusMaslov

private def detLines (a b : Γ) : ℤ :=
  a 0 0 * b 1 0 - b 0 0 * a 1 0

private theorem detLines_mul (g h : Γ) : detLines g (g * h) = h 1 0 := by
  have d := SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at d
  simp only [detLines, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination h 1 0 * d

private theorem first_ne (g : Γ) (h : g 1 0 = 0) : g 0 0 ≠ 0 := by
  have d := SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at d
  exact left_ne_zero_of_mul (d.trans_ne one_ne_zero)

private theorem sign_square (a b : ℤ) (hb : b ≠ 0) : (a * b ^ 2).sign = a.sign := by
  rw [Int.sign_mul, Int.sign_eq_one_of_pos (sq_pos_of_ne_zero hb), mul_one]

private theorem sign_three (a b c : ℤ) (h : a + b = c) :
    a.sign + b.sign - c.sign = (a * b * c).sign := by
  rw [Int.sign_mul, Int.sign_mul]
  rcases lt_trichotomy a 0 with ha|ha|ha <;> rcases lt_trichotomy b 0 with hb|hb|hb
  all_goals first
    | subst a; simp [← h]
    | subst b; simp [← h]
    | simp [Int.sign_eq_neg_one_of_neg ha, Int.sign_eq_one_of_pos hb]
    | simp [Int.sign_eq_one_of_pos ha, Int.sign_eq_neg_one_of_neg hb]
    | simp [Int.sign_eq_neg_one_of_neg ha, Int.sign_eq_neg_one_of_neg hb,
        Int.sign_eq_neg_one_of_neg (show c < 0 by omega)]
    | simp [Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hb,
        Int.sign_eq_one_of_pos (show 0 < c by omega)]

private def area (a b : Γ) := a 1 0 * b 1 0 * detLines a b

private theorem four_lines (a b c : Γ) :
    (area a b).sign + (area b c).sign - (area a c).sign =
      (detLines a b * detLines b c * detLines a c).sign := by
  by_cases ha : a 1 0 = 0
  · rw [show detLines a b * detLines b c * detLines a c = area b c * a 0 0 ^ 2 by
          unfold area detLines; rw [ha]; ring, sign_square _ _ (first_ne a ha)]
    simp [area, ha]
  by_cases hb : b 1 0 = 0
  · rw [show detLines a b * detLines b c * detLines a c = -(area a c * b 0 0 ^ 2) by
          unfold area detLines; rw [hb]; ring, Int.sign_neg, sign_square _ _ (first_ne b hb)]
    simp [area, hb]
  by_cases hc : c 1 0 = 0
  · rw [show detLines a b * detLines b c * detLines a c = area a b * c 0 0 ^ 2 by
          unfold area detLines; rw [hc]; ring, sign_square _ _ (first_ne c hc)]
    simp [area, hc]
  have h := sign_three (area a b * c 1 0 ^ 2) (area b c * a 1 0 ^ 2)
    (area a c * b 1 0 ^ 2) (by unfold area detLines; ring)
  rw [sign_square _ _ hc, sign_square _ _ ha, sign_square _ _ hb] at h
  refine h.trans ?_
  rw [← sign_square (detLines a b * detLines b c * detLines a c)
    ((a 1 0 * b 1 0 * c 1 0) ^ 2) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ha hb) hc))]
  congr 1
  unfold area
  ring

/-- Maslov index of the horizontal meridian, its image by `g` and
its image by `g*h`. -/
def index (g h : Γ) : ℤ := (g 1 0 * (g * h) 1 0 * h 1 0).sign

@[simp] theorem index_one_left (h : Γ) : index 1 h = 0 := by
  simp [index]

@[simp] theorem index_one_right (g : Γ) : index g 1 = 0 := by
  simp [index]

@[simp] theorem index_inv_left (g : Γ) : index g⁻¹ g = 0 := by
  simp [index]

theorem index_cocycle (g h k : Γ) :
    index g h + index (g*h) k = index g (h*k) + index h k := by
  have eq := four_lines g (g * h) (g * h * k)
  unfold area at eq
  rw [detLines_mul, detLines_mul, mul_assoc g h k, detLines_mul] at eq
  unfold index
  rw [mul_assoc g h k]
  rw [add_comm _ ((h 1 0 * _ * k 1 0).sign), ← sub_eq_iff_eq_add]
  exact eq.trans (by congr 1; ring)

variable {G : Type*} [Group G]

/-- The group law obtained by assigning each unit of Maslov weight
the central element `z`. -/
@[ext]
structure Lift (z : Subgroup.center G) where
  base : Γ
  value : G

variable {z : Subgroup.center G}

private theorem commute_power (a : G) (n : ℤ) : (z : G) ^ n * a = a * (z : G) ^ n :=
  ((commute_iff_eq _ _).mpr (Subgroup.mem_center_iff.mp z.property a)).symm.zpow_left n

instance : Group (Lift z) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.base * y.base, x.value * y.value * (z : G) ^ index x.base y.base⟩
  inv x := ⟨x.base⁻¹, x.value⁻¹⟩
  one_mul x := by
    apply Lift.ext
    · exact one_mul x.base
    · change 1 * x.value * _ ^ index 1 x.base = _
      simp
  mul_one x := by
    apply Lift.ext
    · exact mul_one x.base
    · change x.value * 1 * _ ^ index x.base 1 = _
      simp
  inv_mul_cancel x := by
    apply Lift.ext
    · exact inv_mul_cancel x.base
    · change x.value⁻¹ * x.value * _ ^ index x.base⁻¹ x.base = 1
      simp
  mul_assoc x y w := by
    apply Lift.ext
    · exact mul_assoc _ _ _
    · change x.value * y.value * (z : G) ^ index x.base y.base * w.value *
        (z : G) ^ index (x.base*y.base) w.base =
        x.value * (y.value * w.value * (z : G) ^ index y.base w.base) *
          (z : G) ^ index x.base (y.base*w.base)
      rw [mul_assoc (x.value * y.value), commute_power]
      simp only [mul_assoc, ← zpow_add, index_cocycle, add_comm (index y.base w.base)]

/-- Forget the correction to composition. -/
def baseHom (z : Subgroup.center G) : Lift z →* Γ where
  toFun := Lift.base
  map_one' := rfl
  map_mul' _ _ := rfl

theorem value_mul (a b : Lift z) :
    (a * b).value = a.value * b.value * (z : G) ^ index a.base b.base := rfl

/-- The central generator is one *integer* of weight. -/
def unitWeight : Subgroup.center (Multiplicative ℤ) :=
  ⟨.ofAdd 1, Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _⟩

abbrev Weighted := Lift unitWeight

theorem unitWeight_pow (n : ℤ) : (unitWeight : Multiplicative ℤ) ^ n = .ofAdd n := by
  apply Multiplicative.toAdd.injective
  change n • (1 : ℤ) = n
  simp

/-- Addition of integer weights with the Maslov correction. -/
theorem weight_mul (a b : Weighted) :
    (a * b).value.toAdd = a.value.toAdd + b.value.toAdd + index a.base b.base := by
  rw [value_mul, unitWeight_pow]
  rfl

/-- The weight extension of the integral modular group. -/
def extension : GroupExtension (Multiplicative ℤ) Weighted Γ where
  inl := {
    toFun := fun n => ⟨1, n⟩
    map_one' := rfl
    map_mul' := by
      intro a b
      apply Lift.ext
      · exact (one_mul 1).symm
      · rw [value_mul]; simp }
  rightHom := baseHom unitWeight
  inl_injective := fun _ _ eq => congrArg Lift.value eq
  rightHom_surjective := fun g => ⟨⟨g, 1⟩, rfl⟩
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩; rfl
    · intro h
      exact ⟨x.value, Lift.ext (show x.base = 1 from h).symm rfl⟩

theorem extension_central (n : Multiplicative ℤ) (a : Weighted) :
    Commute (extension.inl n) a := by
  change (⟨1, n⟩ : Weighted) * a = a * ⟨1, n⟩
  apply Lift.ext
  · exact (one_mul _).trans (mul_one _).symm
  · rw [value_mul, value_mul]; simp [mul_comm n]

private theorem generator_relations (s t : G)
    (four : s ^ 4 = 1) (cube : (s * t) ^ 3 = s ^ 2 * (z : G)) :
    let a : Lift z⁻¹ := ⟨S, s⟩
    let b : Lift z⁻¹ := ⟨T, t⟩
    a ^ 4 = 1 ∧ (a * b) ^ 3 = a ^ 2 := by
  let a : Lift z⁻¹ := ⟨S, s⟩
  let b : Lift z⁻¹ := ⟨T, t⟩
  have aa : (a*a).value = s*s := by
    rw [value_mul]
    change s*s * _ ^ index S S = _
    rw [show index S S = 0 by decide, zpow_zero, mul_one]
  have ab : (a*b).value = s*t := by
    rw [value_mul]
    change s*t * _ ^ index S T = _
    rw [show index S T = 0 by decide, zpow_zero, mul_one]
  constructor
  · apply Lift.ext
    · exact (by decide : S ^ 4 = 1)
    · change (a ^ 4).value = 1
      rw [show 4 = 2 + 2 by decide, pow_add, sq, value_mul, aa,
        show index (a*a).base (a*a).base = 0 by exact (by decide : index (S*S) (S*S) = 0),
        zpow_zero, mul_one, ← sq s, ← pow_add]
      exact four
  · apply Lift.ext
    · exact (by decide : (S*T) ^ 3 = S ^ 2)
    · change ((a*b)^3).value = (a^2).value
      rw [pow_succ, sq, sq, aa, value_mul, value_mul, ab]
      change (s*t * (s*t) * _ ^ index (S*T) (S*T)) * (s*t) *
        _ ^ index (S*T*(S*T)) (S*T) = s*s
      rw [show index (S*T) (S*T) = 1 by decide,
        show index (S*T*(S*T)) (S*T) = 0 by decide, zpow_one, zpow_zero, mul_one,
        mul_assoc (s*t * (s*t)), (Subgroup.mem_center_iff.mp (z⁻¹).property (s*t)).symm,
        ← mul_assoc, ← sq (s*t), ← pow_succ, cube, Subgroup.coe_inv, mul_inv_cancel_right, sq]

/-- Lift a pair of operators with a scalar cubic defect to an action
of the weighted modular group. No choice of a cube root is necessary. -/
theorem exists_action (s t : G)
    (four : s ^ 4 = 1) (cube : (s * t) ^ 3 = s ^ 2 * (z : G)) :
    ∃ ρ : Weighted →* G, ρ ⟨S, 1⟩ = s ∧ ρ ⟨T, 1⟩ = t ∧
      ∀ n : ℤ, ρ (extension.inl (.ofAdd n)) = (z : G) ^ n := by
  obtain ⟨h₁, h₂⟩ := generator_relations s t four cube
  obtain ⟨σ, hS, hT⟩ := ModularGroupPresentation.exists_hom _ _ h₁ h₂
  have π : (baseHom z⁻¹).comp σ = MonoidHom.id _ :=
    ModularGroupPresentation.hom_ext
      (by rw [MonoidHom.comp_apply, hS]; rfl) (by rw [MonoidHom.comp_apply, hT]; rfl)
  have proj (g : Γ) : (σ g).base = g := DFunLike.congr_fun π g
  let ρ : Weighted →* G := {
    toFun := fun a => (σ a.base).value * (z : G) ^ a.value.toAdd
    map_one' := by
      change (σ 1).value * (z : G) ^ (0 : ℤ) = 1
      rw [map_one, zpow_zero, mul_one]; rfl
    map_mul' := by
      intro a b
      rw [weight_mul, show (a*b).base = a.base * b.base from rfl, map_mul, value_mul,
        proj, proj, Subgroup.coe_inv, inv_zpow, add_comm _ (index a.base b.base),
        zpow_add, zpow_add, mul_assoc (_ * _), inv_mul_cancel_left,
        mul_assoc (σ a.base).value ((z : G) ^ _), ← mul_assoc ((z : G) ^ _),
        commute_power (σ b.base).value]
      simp only [mul_assoc] }
  refine ⟨ρ, ?_, ?_, ?_⟩
  · change (σ S).value * (z : G) ^ (0 : ℤ) = s
    rw [hS, zpow_zero, mul_one]
  · change (σ T).value * (z : G) ^ (0 : ℤ) = t
    rw [hT, zpow_zero, mul_one]
  · intro n
    change (σ 1).value * (z : G) ^ n = _
    rw [map_one]
    exact one_mul _

end TorusMaslov
end CatLib.ModularFunctor
