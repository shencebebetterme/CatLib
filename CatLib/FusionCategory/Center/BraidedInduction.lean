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

section Congruence
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] [F.IsEquivalence] [G.IsEquivalence]

instance (e : F ≅ G) [t : e.hom.IsMonoidal] : (mapEquivalenceIso e).hom.IsMonoidal := by
  refine ⟨Center.ext _ _ ?_,fun X Y => Center.ext _ _ ?_⟩
  · change (𝟙 _ ≫ ε F) ≫ e.hom.app (𝟙_ C) = 𝟙 _ ≫ ε G
    rw [Category.id_comp,Category.id_comp,t.unit]
  · change (𝟙 _ ≫ μ F X.1 Y.1) ≫ e.hom.app (X.1 ⊗ Y.1) =
      (e.hom.app X.1 ⊗ₘ e.hom.app Y.1) ≫ 𝟙 _ ≫ μ G X.1 Y.1
    rw [Category.id_comp,Category.id_comp,t.tensor]

instance (F : C ⥤ D) (H : D ⥤ E) [F.Monoidal] [H.Monoidal] [F.IsEquivalence]
    [H.IsEquivalence] : (mapEquivalenceComp F H).hom.IsMonoidal := by
  refine ⟨Center.ext _ _ ?_,fun X Y => Center.ext _ _ ?_⟩
  · change ((𝟙 _ ≫ ε H) ≫ H.map (𝟙 _ ≫ ε F)) ≫ 𝟙 _ = 𝟙 _ ≫ ε H ≫ H.map (ε F)
    simp
  · change ((𝟙 _ ≫ μ H _ _) ≫ H.map (𝟙 _ ≫ μ F X.1 Y.1)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ H _ _ ≫ H.map (μ F X.1 Y.1)
    simp

end Congruence

variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The induction homomorphism on braided autoequivalence classes. -/
def braidedInductionHom : BraidedAutEquivClass k C →* BraidedAutEquivClass k (Center C) :=
  MonoidHom.mk' (Quotient.lift (fun F : LinearBraidedEquivalence k C C =>
    of (linearMapEquivalence (k := k) F.equiv.functor)) (by
      rintro F G ⟨e,t⟩
      exact of_eq_iff.mpr ⟨mapEquivalenceIso e,inferInstance⟩)) (by
        rintro ⟨F⟩ ⟨T⟩
        symm
        exact of_eq_iff.mpr ⟨mapEquivalenceComp T.equiv.functor F.equiv.functor,inferInstance⟩)

end CatLib.FusionCenter
