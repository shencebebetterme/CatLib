/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:36:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Scalar double braidings

The hexagon multiplies the monodromy scalars and a dual strand inverts one.
These identities do not require semisimplicity or a pivotal structure.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {X Y Z : C} {r s : kˣ}

/-- The double braiding acts on the tensor product with the specified eigenvalue. -/
def ScalarMonodromy (r : kˣ) (X Y : C) : Prop := (doubleBraiding X Y).hom = (r : k) • 𝟙 _

namespace ScalarMonodromy

theorem iff_braiding : ScalarMonodromy r X Y ↔ (β_ X Y).hom = (r : k) • (β_ Y X).inv := by
  change (β_ X Y).hom ≫ (β_ Y X).hom = _ ↔ _
  rw [← cancel_mono (β_ Y X).hom]
  simp

theorem symm (h : ScalarMonodromy r X Y) : ScalarMonodromy r Y X := by
  change (β_ Y X).hom ≫ (β_ X Y).hom = _
  apply (cancel_epi (β_ X Y).hom).mp
  change (β_ X Y).hom ≫ (β_ Y X).hom = _ at h
  rw [← Category.assoc, h, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]

theorem of_mono_right (h : ScalarMonodromy r X Z) (f : Y ⟶ Z) [Mono (X ◁ f)] :
    ScalarMonodromy r X Y := by
  apply (cancel_mono (X ◁ f)).mp
  rw [doubleBraiding_naturality_right, h, Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

theorem one_iff : ScalarMonodromy (1 : kˣ) X Y ↔ Centralizes X Y := by
  simp [ScalarMonodromy, Centralizes]

theorem unit_right (X : C) : ScalarMonodromy (1 : kˣ) X (𝟙_ C) :=
  one_iff.mpr (Centralizes.unit_left X).symm

/-- For a zero fixed object every object belongs to every scalar sector. -/
theorem of_isZero_left [MonoidalPreadditive C] (r : kˣ) (h : Limits.IsZero X) (Y : C) :
    ScalarMonodromy r X Y := ((tensorRight Y).map_isZero h).eq_of_src _ _

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- EGNO 8.22.1(i). -/
theorem tensor_left (hx : ScalarMonodromy r X Z) (hy : ScalarMonodromy s Y Z) :
    ScalarMonodromy (r * s) (X ⊗ Y) Z := by
  rw [iff_braiding] at *
  rw [braiding_tensor_left_hom, braiding_tensor_right_inv, hx, hy]
  simp [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, smul_smul]

theorem tensor_right (hy : ScalarMonodromy r X Y) (hz : ScalarMonodromy s X Z) :
    ScalarMonodromy (r * s) X (Y ⊗ Z) := (hy.symm.tensor_left hz.symm).symm

/-- EGNO 8.22.1(ii), for any choice of exact pairing. -/
theorem dual_left {D : C} [ExactPairing X D] (h : ScalarMonodromy r X Y) :
    ScalarMonodromy r⁻¹ D Y := by
  rw [iff_braiding, braiding_dual_mate X D Y, inverse_braiding_dual_mate X D Y]
  have cross := iff_braiding.mp h.symm
  have invCross : (β_ X Y).inv = ((r⁻¹ : kˣ) : k) • (β_ Y X).hom := by
    rw [cross, smul_smul]; simp
  rw [invCross, MonoidalLinear.whiskerLeft_smul]
  simp only [Linear.smul_comp, Linear.comp_smul]
  exact (tensorRightHomLinearEquiv k _ X D Y).map_smul _ _

theorem dual_right {D : C} [ExactPairing Y D] (h : ScalarMonodromy r X Y) :
    ScalarMonodromy r⁻¹ X D := h.symm.dual_left.symm

end ScalarMonodromy
end CatLib

