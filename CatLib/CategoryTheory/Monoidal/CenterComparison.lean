/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:27:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.CategoryTheory.Monoidal.PairSections

/-! # Comparing central functors along a monoidal equivalence

To compare two actions valued in centers it suffices to compare their
underlying functors and check the half-braiding only on the image.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {P C D : Type*} [Category* P] [Category* C] [Category* D]
    [MonoidalCategory P] [MonoidalCategory C] [MonoidalCategory D]
    (K : C ⥤ D) [K.Monoidal] [K.IsEquivalence]

theorem mapEquivalence_tensor (X Y : Center C) :
    (μ (mapEquivalence K) X Y).f = μ K X.1 Y.1 :=
  id_comp _

/-- A monoidal comparison on carriers preserving the crossings with each
object in the equivalence image gives a comparison over the center. -/
theorem compareOver (F : P ⥤ Center C) (G : P ⥤ Center D) [F.Monoidal] [G.Monoidal]
    (i : G ⋙ Center.forget D ≅ (F ⋙ Center.forget C) ⋙ K)
    (t : ∀ X Y, (μ G X Y).f ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ K (F.obj X).1 (F.obj Y).1 ≫ K.map (μ F X Y).f)
    (h : ∀ X S, i.hom.app X ▷ K.obj S ≫ μ K (F.obj X).1 S ≫ K.map ((F.obj X).2.β S).hom =
      ((G.obj X).2.β (K.obj S)).hom ≫ K.obj S ◁ i.hom.app X ≫ μ K S (F.obj X).1) :
    MonoidallyIsomorphic G (F ⋙ mapEquivalence K) := by
  let e : G ≅ F ⋙ mapEquivalence K := NatIso.ofComponents
    (fun X => Center.isoMk ⟨i.hom.app X,
      RelativeCenter.comm_of_image K (X := G.obj X) (Y := (mapEquivalence K).obj (F.obj X))
        (i.hom.app X) (fun S => by
          apply (cancel_mono (μ K S (F.obj X).1)).mp
          rw [mapEquivalence_crossing, assoc, assoc, assoc, Functor.Monoidal.δ_μ,
            comp_id, assoc, h])⟩)
    (fun f => Center.ext _ _ (i.hom.naturality f))
  refine ⟨e, isMonoidal_of_tensor e.hom (fun X Y => Center.ext _ _ ?_)⟩
  change _ = (i.hom.app X ⊗ₘ i.hom.app Y) ≫
    (μ (mapEquivalence K) (F.obj X) (F.obj Y)).f ≫ K.map (μ F X Y).f
  rw [mapEquivalence_tensor]
  exact t X Y

end CatLib.FusionCenter

namespace CatLib.MonoidallyIsomorphic
open CategoryTheory MonoidalCategory

/-- Compare two tensor products of functors along a braided functor. -/
theorem comparePairs {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]
    {F : A ⥤ C} {G : B ⥤ C} [F.Monoidal] [G.Monoidal]
    {F' : A ⥤ D} {G' : B ⥤ D} [F'.Monoidal] [G'.Monoidal]
    (H : C ⥤ D) [H.Braided] (a : MonoidallyIsomorphic F' (F ⋙ H))
    (b : MonoidallyIsomorphic G' (G ⋙ H)) :
    MonoidallyIsomorphic (F'.prod G' ⋙ tensor D) ((F.prod G ⋙ tensor C) ⋙ H) := by
  exact ((prod F' G' a b).whiskerRight (tensor D)).trans <|
    (assoc (F.prod G) (H.prod H) (tensor D)).trans <|
    ((tensor_comp H).whiskerLeft (F.prod G)).trans (assoc _ _ _).symm

end CatLib.MonoidallyIsomorphic
