/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:43:24 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SelfBraiding
public import CatLib.CategoryTheory.Monoidal.FiniteInvertibleClasses
public import CatLib.CategoryTheory.Monoidal.LineScalars
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # Self-braiding on the group of invertible classes (EGNO 8.4.2)

In a linear braided category with scalar endomorphisms of the unit, self-braiding is
a quadratic function on its invertible classes. For a pointed fusion
category these classes are exactly the simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding

open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (scalars : HasScalarEnd k (𝟙_ C))
local notation "I" => (Skeleton C)ˣ

abbrev rep (u : (Skeleton C)ˣ) : C := (fromSkeleton C).obj u.val

omit [Preadditive C] [BraidedCategory C] [MonoidalPreadditive C] in
theorem invertible (u : (Skeleton C)ˣ) : IsTensorInvertible (rep u) :=
  (isTensorInvertible_iff_isUnit _).mpr ((toSkeleton_fromSkeleton_obj u.val).symm ▸ u.isUnit)

def pair (u v : (Skeleton C)ˣ) : rep u ⊗ rep v ≅ rep (u*v) := by
  apply Classical.choice
  apply toSkeleton_eq_toSkeleton_iff.mp
  simp only [rep, Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, Units.val_mul]

/-- The scalar of the self-braiding of an invertible class. -/
def self (u : I) : kˣ :=
  (exists_unit_smul_id (((invertible u).tensor (invertible u)).hasScalarEnd scalars).bijective_algebraMap
    (β_ (rep u) (rep u))).choose

/-- The scalar of the double crossing on a pair of invertible classes. -/
def monodromy (u v : I) : kˣ :=
  (exists_unit_smul_id (((invertible u).tensor (invertible v)).hasScalarEnd scalars).bijective_algebraMap
    (β_ (rep u) (rep v) ≪≫ β_ (rep v) (rep u))).choose

theorem self_spec (u : I) : (β_ (rep u) (rep u)).hom = (self scalars u : k) • 𝟙 _ :=
  (exists_unit_smul_id (((invertible u).tensor (invertible u)).hasScalarEnd scalars).bijective_algebraMap (β_ (rep u) (rep u))).choose_spec

theorem monodromy_spec (u v : I) : (β_ (rep u) (rep v)).hom ≫ (β_ (rep v) (rep u)).hom =
    (monodromy scalars u v : k) • 𝟙 _ :=
  (exists_unit_smul_id (((invertible u).tensor (invertible v)).hasScalarEnd scalars).bijective_algebraMap
    (β_ (rep u) (rep v) ≪≫ β_ (rep v) (rep u))).choose_spec

/-- Computing on any isomorphic object gives the same self-braiding scalar. -/
theorem self_spec_of_iso {u : I} {X : C} (e : X ≅ rep u) :
    (β_ X X).hom = (self scalars u : k) • 𝟙 _ := by
  apply (cancel_mono (e.hom ⊗ₘ e.hom)).mp
  rw [← braiding_naturality, self_spec scalars u, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

private theorem crossing_spec {u v : I} {X Y : C} (e : X ≅ rep u) (f : Y ≅ rep v) :
    (β_ X Y).hom = (monodromy scalars u v : k) • (β_ Y X).inv := by
  apply (cancel_mono (f.hom ⊗ₘ e.hom)).mp
  rw [← braiding_naturality, crossing_of_double (monodromy_spec scalars u v),
    Linear.comp_smul, Linear.smul_comp, braiding_inv_naturality]

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
private theorem scalar_unique {X Y : C} (f : X ⟶ Y) (hf : f ≠ 0) {a b : kˣ}
    (eq : (a : k) • f = (b : k) • f) : a = b :=
  Units.ext (smul_left_injective k hf eq)

omit [BraidedCategory C] in
include scalars in
private theorem id_ne {X : C} (hx : IsTensorInvertible X) : 𝟙 X ≠ 0 :=
  (hx.hasScalarEnd scalars).id_ne_zero

theorem monodromy_mul (u v w : I) :
    monodromy scalars (u*v) w = monodromy scalars u w * monodromy scalars v w := by
  let X := rep u ⊗ rep v
  let Z := rep w
  have eq := (crossing_spec scalars (pair u v) (Iso.refl Z)).symm.trans
    (double_tensor (rep u) (rep v) Z _ _
      (crossing_spec scalars (Iso.refl _) (Iso.refl Z)) (crossing_spec scalars (Iso.refl _) (Iso.refl Z)))
  apply scalar_unique (β_ Z X).inv _ eq
  intro h
  exact id_ne scalars ((invertible w).tensor ((invertible u).tensor (invertible v)))
    (by simpa [h] using (β_ Z X).hom_inv_id.symm)

theorem self_mul (u v : I) :
    self scalars (u*v) = self scalars u * self scalars v * monodromy scalars v u := by
  have e := (self_spec_of_iso scalars (pair u v)).symm.trans
    (self_tensor (rep u) (rep v) _ _ _ (self_spec scalars u) (self_spec scalars v)
      (crossing_spec scalars (Iso.refl _) (Iso.refl _)))
  exact scalar_unique (𝟙 _) (id_ne scalars (((invertible u).tensor (invertible v)).tensor
    ((invertible u).tensor (invertible v)))) e

theorem monodromy_comm (u v : I) : monodromy scalars u v = monodromy scalars v u := by
  have e := (self_mul scalars v u).symm
  rw [mul_comm v u, self_mul, mul_comm (self scalars v) (self scalars u)] at e
  exact mul_left_cancel e

theorem monodromy_self (u : I) : monodromy scalars u u = self scalars u * self scalars u := by
  have e := (monodromy_spec scalars u u).symm
  rw [self_spec scalars u, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at e
  exact scalar_unique (𝟙 _) (id_ne scalars ((invertible u).tensor (invertible u))) e

theorem self_inv (u : I) : self scalars u⁻¹ = self scalars u := by
  have m (v : I) : monodromy scalars 1 v = 1 := by
    have e := (monodromy_mul scalars 1 1 v).symm
    simpa using e
  have one : self scalars 1 = 1 := by
    have e := (self_mul scalars 1 1).symm
    simpa [m] using e
  have h := monodromy_mul scalars u u⁻¹ u
  rw [mul_inv_cancel, m, monodromy_self, monodromy_comm scalars u⁻¹ u] at h
  have e := self_mul scalars u⁻¹ u
  rw [inv_mul_cancel, one] at e
  exact mul_right_cancel (mul_right_cancel (e.symm.trans h))

/-- EGNO 8.4.2. Its underlying function is the actual categorical self-braiding.
Finiteness serves only to bundle the finite pre-metric group. -/
def preMetricForm [Finite (Skeleton C)ˣ] : PreMetricForm k (Skeleton C)ˣ where
  q := self scalars
  inv := self_inv scalars
  polar_mul x y z := by
    have b (a b : I) : polarization (self scalars) a b = monodromy scalars a b := by
      rw [polarization, self_mul, mul_div_cancel_left, monodromy_comm]
    rw [b, b, b, monodromy_mul]

section Finite

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteTensorCategory k C]

/-- Finiteness of the invertible classes is inherited from the finiteness of simples. -/
theorem finiteUnits : Finite (Skeleton C)ˣ := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  exact finite_tensorUnits

/-- The pre-metric group of the invertible classes of a braided finite tensor
category over an arbitrary field. -/
def fusionForm [BraidedCategory C] :
    letI := finiteUnits k C
    PreMetricForm k (Skeleton C)ˣ := by
  let := finiteUnits k C
  exact preMetricForm (hasScalarEnd_unit k (C := C))

end Finite
end CatLib.PointedBraiding
