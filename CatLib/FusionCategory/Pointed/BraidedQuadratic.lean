/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:43:24 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SelfBraiding

/-! # Self-braiding on the group of invertible classes (EGNO 8.4.2)

In a split linear braided category with simple unit, the self-braiding is
a quadratic function on its invertible classes. For a pointed fusion
category these classes are exactly the simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding

open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [Simple (𝟙_ C)] (split : IsSplit k C)
local notation "I" => (Skeleton C)ˣ

abbrev rep (u : (Skeleton C)ˣ) : C := (fromSkeleton C).obj u.val

omit [Abelian C] [BraidedCategory C] [MonoidalPreadditive C] [Simple (𝟙_ C)] in
theorem invertible (u : (Skeleton C)ˣ) : IsTensorInvertible (rep u) :=
  (isTensorInvertible_iff_isUnit _).mpr ((toSkeleton_fromSkeleton_obj u.val).symm ▸ u.isUnit)

def pair (u v : (Skeleton C)ˣ) : rep u ⊗ rep v ≅ rep (u*v) := by
  apply Classical.choice
  apply toSkeleton_eq_toSkeleton_iff.mp
  simp only [rep, Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, Units.val_mul]

/-- The scalar of the self-braiding of an invertible class. -/
def self (u : I) : kˣ :=
  (exists_unit_smul_id (@split _ ((invertible u).tensor (invertible u)).simple)
    (β_ (rep u) (rep u))).choose

/-- The scalar of the double crossing on a pair of invertible classes. -/
def monodromy (u v : I) : kˣ :=
  (exists_unit_smul_id (@split _ ((invertible u).tensor (invertible v)).simple)
    (β_ (rep u) (rep v) ≪≫ β_ (rep v) (rep u))).choose

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem self_spec (u : I) : (β_ (rep u) (rep u)).hom = (self split u : k) • 𝟙 _ :=
  (exists_unit_smul_id (@split _ ((invertible u).tensor (invertible u)).simple) (β_ (rep u) (rep u))).choose_spec

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem monodromy_spec (u v : I) : (β_ (rep u) (rep v)).hom ≫ (β_ (rep v) (rep u)).hom =
    (monodromy split u v : k) • 𝟙 _ :=
  (exists_unit_smul_id (@split _ ((invertible u).tensor (invertible v)).simple)
    (β_ (rep u) (rep v) ≪≫ β_ (rep v) (rep u))).choose_spec

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Computing on any isomorphic object gives the same self-braiding scalar. -/
theorem self_spec_of_iso {u : I} {X : C} (e : X ≅ rep u) :
    (β_ X X).hom = (self split u : k) • 𝟙 _ := by
  apply (cancel_mono (e.hom ⊗ₘ e.hom)).mp
  rw [← braiding_naturality, self_spec split u, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
private theorem crossing_spec {u v : I} {X Y : C} (e : X ≅ rep u) (f : Y ≅ rep v) :
    (β_ X Y).hom = (monodromy split u v : k) • (β_ Y X).inv := by
  apply (cancel_mono (f.hom ⊗ₘ e.hom)).mp
  rw [← braiding_naturality, crossing_of_double (monodromy_spec split u v),
    Linear.comp_smul, Linear.smul_comp, braiding_inv_naturality]

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [Simple (𝟙_ C)] in
private theorem scalar_unique {X Y : C} (f : X ⟶ Y) (hf : f ≠ 0) {a b : kˣ}
    (eq : (a : k) • f = (b : k) • f) : a = b :=
  Units.ext (smul_left_injective k hf eq)

omit [BraidedCategory C] [MonoidalPreadditive C] in
private theorem id_ne {X : C} (hx : IsTensorInvertible X) : 𝟙 X ≠ 0 := by
  let := hx.simple
  exact fun h => Simple.not_isZero X ((Limits.IsZero.iff_id_eq_zero X).mpr h)

theorem monodromy_mul (u v w : I) :
    monodromy split (u*v) w = monodromy split u w * monodromy split v w := by
  let X := rep u ⊗ rep v
  let Z := rep w
  have eq := (crossing_spec split (pair u v) (Iso.refl Z)).symm.trans
    (double_tensor (rep u) (rep v) Z _ _
      (crossing_spec split (Iso.refl _) (Iso.refl Z)) (crossing_spec split (Iso.refl _) (Iso.refl Z)))
  apply scalar_unique (β_ Z X).inv _ eq
  intro h
  exact id_ne ((invertible w).tensor ((invertible u).tensor (invertible v)))
    (by simpa [h] using (β_ Z X).hom_inv_id.symm)

theorem self_mul (u v : I) :
    self split (u*v) = self split u * self split v * monodromy split v u := by
  have e := (self_spec_of_iso split (pair u v)).symm.trans
    (self_tensor (rep u) (rep v) _ _ _ (self_spec split u) (self_spec split v)
      (crossing_spec split (Iso.refl _) (Iso.refl _)))
  exact scalar_unique (𝟙 _) (id_ne (((invertible u).tensor (invertible v)).tensor
    ((invertible u).tensor (invertible v)))) e

theorem monodromy_comm (u v : I) : monodromy split u v = monodromy split v u := by
  have e := (self_mul split v u).symm
  rw [mul_comm v u, self_mul, mul_comm (self split v) (self split u)] at e
  exact mul_left_cancel e

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem monodromy_self (u : I) : monodromy split u u = self split u * self split u := by
  have e := (monodromy_spec split u u).symm
  rw [self_spec split u, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at e
  exact scalar_unique (𝟙 _) (id_ne ((invertible u).tensor (invertible u))) e

theorem self_inv (u : I) : self split u⁻¹ = self split u := by
  have m (v : I) : monodromy split 1 v = 1 := by
    have e := (monodromy_mul split 1 1 v).symm
    simpa using e
  have one : self split 1 = 1 := by
    have e := (self_mul split 1 1).symm
    simpa [m] using e
  have h := monodromy_mul split u u⁻¹ u
  rw [mul_inv_cancel, m, monodromy_self, monodromy_comm split u⁻¹ u] at h
  have e := self_mul split u⁻¹ u
  rw [inv_mul_cancel, one] at e
  exact mul_right_cancel (mul_right_cancel (e.symm.trans h))

/-- EGNO 8.4.2. Its underlying function is the actual categorical self-braiding.
Finiteness serves only to bundle the finite pre-metric group. -/
def preMetricForm [Finite (Skeleton C)ˣ] : PreMetricForm k (Skeleton C)ˣ where
  q := self split
  inv := self_inv split
  polar_mul x y z := by
    have b (a b : I) : polarization (self split) a b = monodromy split a b := by
      rw [polarization, self_mul, mul_div_cancel_left, monodromy_comm]
    rw [b, b, b, monodromy_mul]

section Pointed

variable (k : Type*) [Field k] (C : Type*) [Category* C] [PointedFusionCategory k C]

/-- Finiteness of the grading group is inherited from the finiteness of simples. -/
theorem finiteUnits : Finite (Skeleton C)ˣ := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  exact Finite.of_equiv _ (simpleClassEquivTensorUnits ((inferInstance : PointedTensorCategory k C).pointed))

/-- The pre-metric group of an arbitrary pointed braided fusion category over
an algebraically closed field. Characteristic zero is unnecessary. -/
def fusionForm [BraidedCategory C] [IsAlgClosed k] :
    letI := finiteUnits k C
    PreMetricForm k (Skeleton C)ˣ := by
  let := finiteUnits k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact preMetricForm (split_of_isAlgClosed C k)

end Pointed
end CatLib.PointedBraiding
