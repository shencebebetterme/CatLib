/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:52:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.RigidLineator
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-! # Strong module functors detected on the neutral component

For a grading on objects, suppose that each degree `g` admits `B, U` of degrees
`g⁻¹, g` with `𝟙_ C` a retract of `B ⊗ U`. For `W` of degree `g⁻¹`, both
`B ⊗ U` and `U ⊗ W` are neutral. The two corresponding associativity squares
give two consecutive invertible composites of three lineators. The retract
then detects invertibility of the original lineator at `W`.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace GradedLineator

variable {C M N G : Type*} [Category* C] [MonoidalCategory C] [Group G]
  [Category* M] [MonoidalLeftAction C M] [Category* N] [MonoidalLeftAction C N]

/-- The middle arrow of `f ≫ g ≫ h` is invertible when both adjacent composites are. -/
theorem isIso_middle {a b c d : N} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    [IsIso (f ≫ g)] [IsIso (g ≫ h)] : IsIso g := by
  let := mono_of_mono g h
  let : IsSplitEpi g := IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  exact isIso_of_mono_of_isSplitEpi g

/-- If `𝟙_ C` retracts off `B ⊗ U`, the composite action of `B` and `U` detects isomorphisms. -/
theorem isIso_of_double_action {B U : C} (r : Retract (𝟙_ C) (B ⊗ U))
    {m n : N} (f : m ⟶ n) [IsIso (B ⊴ₗ U ⊴ₗ f)] : IsIso f := by
  have h : IsIso ((B ⊗ U) ⊴ₗ f) := by rw [tensor_actionHomRight]; infer_instance
  let t := (curriedAction C N).flip.map f
  have : IsIso ((𝟙_ C) ⊴ₗ f) :=
    MorphismProperty.of_retract (P := MorphismProperty.isomorphisms N) (t.retractArrowApp r) h
  exact IsIso.of_isIso_fac_left (actionUnitIso_hom_naturality (C := C) f)

variable (d : C → G) (mul : ∀ X Y : C, d (X ⊗ Y) = d X * d Y)
  (cover : ∀ g : G, ∃ B U : C, d B = g⁻¹ ∧ d U = g ∧ Nonempty (Retract (𝟙_ C) (B ⊗ U)))
  (F : M ⥤ N)

include mul cover

/-- For a lax module functor, invertibility of `μₗ F X m` on `d X = 1` suffices. -/
theorem lax [F.LaxLeftLinear C] (neutral : ∀ X, d X = 1 → ∀ m, IsIso (μₗ F X m))
    (W : C) (m : M) : IsIso (μₗ F W m) := by
  obtain ⟨B, U, hB, hU, ⟨r⟩⟩ := cover (d W)⁻¹
  have pair (X Y : C) (n : M) (h : d (X ⊗ Y) = 1) :
      IsIso (X ⊴ₗ μₗ F Y n ≫ μₗ F X (Y ⊙ₗ n)) := by
    have := neutral _ h n
    exact IsIso.of_isIso_fac_left (μₗ_associativity F X Y n).symm
  have := pair U W m (by rw [mul, hU, inv_mul_cancel])
  have := pair B U (W ⊙ₗ m) (by rw [mul, hB, hU, inv_mul_cancel])
  have : IsIso (B ⊴ₗ U ⊴ₗ μₗ F W m ≫ B ⊴ₗ μₗ F U (W ⊙ₗ m)) := by
    rw [← actionHomRight_comp]
    exact (actionLeft N B).map_isIso _
  have := isIso_middle (B ⊴ₗ U ⊴ₗ μₗ F W m) (B ⊴ₗ μₗ F U (W ⊙ₗ m)) (μₗ F B (U ⊙ₗ W ⊙ₗ m))
  have := IsIso.of_isIso_comp_right (B ⊴ₗ U ⊴ₗ μₗ F W m) (B ⊴ₗ μₗ F U (W ⊙ₗ m))
  exact isIso_of_double_action r _

/-- For an oplax module functor, invertibility of `δₗ F X m` on `d X = 1` suffices. -/
theorem oplax [F.OplaxLeftLinear C] (neutral : ∀ X, d X = 1 → ∀ m, IsIso (δₗ F X m))
    (W : C) (m : M) : IsIso (δₗ F W m) := by
  obtain ⟨B, U, hB, hU, ⟨r⟩⟩ := cover (d W)⁻¹
  have pair (X Y : C) (n : M) (h : d (X ⊗ Y) = 1) :
      IsIso (δₗ F X (Y ⊙ₗ n) ≫ X ⊴ₗ δₗ F Y n) := by
    have := neutral _ h n
    exact IsIso.of_isIso_fac_left (δₗ_associativity F X Y n).symm
  have := pair U W m (by rw [mul, hU, inv_mul_cancel])
  have := pair B U (W ⊙ₗ m) (by rw [mul, hB, hU, inv_mul_cancel])
  have : IsIso (B ⊴ₗ δₗ F U (W ⊙ₗ m) ≫ B ⊴ₗ U ⊴ₗ δₗ F W m) := by
    rw [← actionHomRight_comp]
    exact (actionLeft N B).map_isIso _
  have := isIso_middle (δₗ F B (U ⊙ₗ W ⊙ₗ m)) (B ⊴ₗ δₗ F U (W ⊙ₗ m)) (B ⊴ₗ U ⊴ₗ δₗ F W m)
  have := IsIso.of_isIso_comp_left (B ⊴ₗ δₗ F U (W ⊙ₗ m)) (B ⊴ₗ U ⊴ₗ δₗ F W m)
  exact isIso_of_double_action r _

/-- Right duals on `d⁻¹(1)` make every lax module functor strong. -/
@[instance_reducible] def strongLax [F.LaxLeftLinear C]
    (right : ∀ X, d X = 1 → HasRightDual X) : F.LeftLinear C := by
  letI : ∀ X : C, ∀ m : M, IsIso (μₗ F X m) := lax d mul cover F fun X h m => by
    let := right X h
    exact (ModuleLineator.iso F X (Xᘁ) m).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso (C := C) F

/-- Left duals on `d⁻¹(1)` make every oplax module functor strong. -/
@[instance_reducible] def strongOplax [F.OplaxLeftLinear C]
    (left : ∀ X, d X = 1 → HasLeftDual X) : F.LeftLinear C := by
  letI : ∀ X : C, ∀ m : M, IsIso (δₗ F X m) := oplax d mul cover F fun X h m => by
    let := left X h
    exact (ModuleColineator.iso F (ᘁX) X m).isIso_hom
  exact ModuleColineator.strongOfIsIso (C := C) F

end GradedLineator
end CatLib
