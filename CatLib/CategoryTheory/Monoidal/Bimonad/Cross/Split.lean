/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:29:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.ProductIso

/-! # A split Hopf monad is a cross product with a central Hopf algebra -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] {T P : Monad C} [IsBimonad T] [IsBimonad P]
    {f : T ⟶ P} (t : IsBimonadHom f)
local notation "R" => Monad.algebraFunctorOfMonadHom f
variable {g : P ⟶ T} (s : IsBimonadHom g) (h : f ≫ g = 𝟙 T)
local notation "W" => Monad.algebraFunctorOfMonadHom g
variable {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ Monad.algebraFunctorOfMonadHom f)

theorem change_factor (A : Augmented T.Algebra)
    (l : LeftFusionInvertible A.T) (r : RightFusionInvertible A.T)
    (u : product T A.T ≅ P) (m : IsBimonadHom u.hom)
    (c : inclusion T A.T ≫ u.hom = f) (d : u.hom ≫ g = projection A.a) :
    ∃ B : CentralBialg T.Algebra, B.IsHopf ∧
      ∃ i : P ≅ product T B.realize.T, IsBimonadHom i.hom ∧
        f ≫ i.hom = inclusion T B.realize.T ∧ i.hom ≫ projection B.realize.a = g := by
  let z := A.a.regular (l _)
  let B := A.central z
  let j : A ≅ B.realize := A.comparison z
  have b : B.IsHopf := (B.criterion.1.trans B.criterion.2).mp
    ⟨(Augmented.left_iff_iso j).mp l,(Augmented.right_iff_iso j).mp r⟩
  refine ⟨B,b,u.symm ≪≫ augmentedIso j,m.inv.comp (augmentedIso_bimonad j),?_,?_⟩
  · change f ≫ u.inv ≫ productMap j.hom.f = _
    rw [← c,assoc,u.hom_inv_id_assoc]
    exact inclusion_productMap j.hom.f
  · change (u.inv ≫ productMap j.hom.f) ≫ projection B.realize.a = g
    rw [assoc,productMap_projection,← d,u.inv_hom_id_assoc]

include t s h

theorem split_comparison
    (l : letI := quotientBimonad a t
         LeftFusionInvertible a.toMonad)
    (r : letI := quotientBimonad a t
         RightFusionInvertible a.toMonad) :
    ∃ B : CentralBialg T.Algebra, B.IsHopf ∧
      ∃ i : P ≅ product T B.realize.T, IsBimonadHom i.hom ∧
        f ≫ i.hom = inclusion T B.realize.T ∧ i.hom ≫ projection B.realize.a = g := by
  let := quotientBimonad a t
  let A : Augmented T.Algebra := ⟨a.toMonad,augmentation a t s h⟩
  exact change_factor A l r (productQuotient f a) (productQuotient_bimonad a t)
    (inclusion_quotient a) (quotient_projection h a t s)

/-- Corollary 5.12. The comparison identifies both specified maps of the retract. -/
theorem split_hopf [HasReflexiveCoequalizers C] (pp : PreservesReflexive P.toFunctor)
    (l : LeftFusionInvertible T) (k : LeftFusionInvertible P)
    (l' : RightFusionInvertible T) (k' : RightFusionInvertible P)
    (r : ∀ X : C, PreservesReflexive (tensorRight X))
    (w : ∀ X : C, PreservesReflexive (tensorLeft X)) :
    ∃ B : CentralBialg T.Algebra, B.IsHopf ∧
      ∃ i : P ≅ product T B.realize.T, IsBimonadHom i.hom ∧
        f ≫ i.hom = inclusion T B.realize.T ∧ i.hom ≫ projection B.realize.a = g := by
  let b := adj f (hasPairs f pp)
  have pt : PreservesReflexive T.toFunctor := retract_preserves h pp
  exact split_comparison t s h b (left_quotient t pt pp b l k r)
    (right_quotient t pt pp b l' k' w)

end CatLib.Bimonad.Cross
