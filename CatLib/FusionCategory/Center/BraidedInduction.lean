/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:12:39 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionClasses
public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor
public import CatLib.TensorCategory.Trivializable
public import CatLib.TensorCategory.Braided.Twist

/-! # Induction of braided autoequivalences on the center and its positive section -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open BraidedAutEquivClass RelativeCenter RelativeHalfBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Transport
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.IsEquivalence]

/-- A braided equivalence takes the positive lift to the positive lift. -/
def positiveTransport (X : C) :
    (mapEquivalence F).obj (Center.ofBraidedObj X) ≅ Center.ofBraidedObj (F.obj X) := by
  refine @Center.isoMk _ _ _ _ _ ⟨𝟙 (F.obj X),comm_of_image F
    (X := (mapEquivalence F).obj (Center.ofBraidedObj X))
    (Y := Center.ofBraidedObj (F.obj X)) _ ?_⟩ (inferInstance : IsIso (𝟙 (F.obj X)))
  intro Y
  change 𝟙 _ ▷ F.obj Y ≫ (β_ (F.obj X) (F.obj Y)).hom =
    (extendedCrossing F (ofTensorFunctor F (Center.ofBraidedObj X))).hom.app (F.obj Y) ≫
      F.obj Y ◁ 𝟙 _
  rw [extendedCrossing_image]
  change _ = (μ F X Y ≫ F.map (β_ X Y).hom ≫ δ F Y X) ≫ _
  rw [← Category.assoc (μ F X Y),Functor.LaxBraided.braided]
  simp
  exact (Category.comp_id _).symm

theorem map_positive : MonoidallyIsomorphic
    (Center.ofBraided C ⋙ mapEquivalence F) (F ⋙ Center.ofBraided D) := by
  let i : Center.ofBraided C ⋙ mapEquivalence F ≅ F ⋙ Center.ofBraided D :=
    NatIso.ofComponents (positiveTransport F) (fun f =>
      Center.ext _ _ ((Category.comp_id (F.map f)).trans (Category.id_comp _).symm))
  refine ⟨i,⟨Center.ext _ _ ?_,fun X Y => Center.ext _ _ ?_⟩⟩
  · change ((𝟙 _ ≫ ε F) ≫ F.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε F
    simp
  · change ((𝟙 _ ≫ μ F X Y) ≫ F.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ F _ _
    simp

end Transport

variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The induction homomorphism on braided autoequivalence classes. -/
def braidedInductionHom : BraidedAutEquivClass k C →* BraidedAutEquivClass k (Center C) :=
  (inductionHom k C).comp (BraidedAutEquivClass.toTensor k C)

theorem braidedInductionHom_injective : Function.Injective (braidedInductionHom k C) :=
  (inductionHom_injective k).comp (BraidedAutEquivClass.toTensor_injective k)

end CatLib.FusionCenter
