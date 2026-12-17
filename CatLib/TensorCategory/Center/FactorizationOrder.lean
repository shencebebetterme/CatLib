/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:56:26 +08:00
-/
module

public import CatLib.TensorCategory.Center.FactorizationCriterion
public import CatLib.CategoryTheory.Abelian.DeligneTransport

/-! # Exchanging the two inputs in a factorization

The regular bimodule comparison has the negative embedding first.
Change the Deligne model by swapping the arguments, then use the braiding
in the target to put the positive embedding first as in EGNO 8.6.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Swap
universe u v
variable {k : Type*} [Field k] {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]

/-- Exchange the variables of a separately right exact bilinear functor. -/
def RightExactBilinearFunctor.swap :
    RightExactBilinearFunctor k C D P ⥤ RightExactBilinearFunctor k D C P where
  obj F := ⟨CategoryTheory.Prod.swap D C ⋙ F.obj, F.property.2, F.property.1⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft (CategoryTheory.Prod.swap D C) f.hom)

instance : (RightExactBilinearFunctor.swap (k := k) (C := C) (D := D) (P := P)).IsEquivalence :=
  Functor.IsEquivalence.mk' RightExactBilinearFunctor.swap (Iso.refl _) (Iso.refl _)

/-- The same target equipped with the exterior tensor product in the other order. -/
def DeligneTensorProduct.swap (S : DeligneTensorProduct.{v,u} k C D P) :
    DeligneTensorProduct.{v,u} k D C P where
  tensor := RightExactBilinearFunctor.swap.obj S.tensor
  universal E _ _ _ := by
    have := S.universal E
    exact inferInstanceAs ((deligneRestriction k E S.tensor ⋙
      RightExactBilinearFunctor.swap).IsEquivalence)

end Swap

namespace FusionCenter
open Functor

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C]

/-- Factor out an equivalence common to the two sections. -/
def sectionOfComparison {B : Type*} [Category* B] (G : A ⥤ B) [G.IsEquivalence]
    {F : C ⥤ B} {L : C ⥤ A} (e : F ≅ L ⋙ G) :
    F ⋙ G.asEquivalence.inverse ≅ L :=
  isoWhiskerRight e _ ≪≫ associator _ _ _ ≪≫
    isoWhiskerLeft L G.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor L

/-- If a monoidal functor has the two specified restrictions in reverse order,
it agrees with the canonical pair functor after reordering the inputs. -/
def orderedPairIso (e : C ⥤ D) (K : C × D ⥤ Center C) [K.Monoidal]
    (neg : Prod.sectL C (𝟙_ D) ⋙ K ≅ reverseBraided (A := C))
    (pos : e ⋙ Prod.sectR (𝟙_ C) D ⋙ K ≅ Center.ofBraided C) :
    CategoryTheory.Prod.swap C C ⋙ (𝟭 C).prod e ⋙ K ≅ pairFunctor C :=
  isoWhiskerLeft (CategoryTheory.Prod.swap C C) (isoWhiskerLeft ((𝟭 C).prod e) (productFactorIso K).symm) ≪≫
    isoWhiskerLeft (CategoryTheory.Prod.swap C C)
      (isoWhiskerRight (NatIso.prod neg pos) (tensor (Center C))) ≪≫
    NatIso.ofComponents (fun p =>
      β_ ((reverseBraided (A := C)).obj p.2) ((Center.ofBraided C).obj p.1)) (by
        intro p q f
        exact BraidedCategory.braiding_naturality ((reverseBraided (A := C)).map f.2)
          ((Center.ofBraided C).map f.1))

end FusionCenter
end CatLib
