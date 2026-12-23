/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:43:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Functoriality
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Colimits

/-! # Centralizers of arbitrary endofunctors preserve colimits -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Centralizer
open CategoryTheory MonoidalCategory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {Q : C ⥤ C} (P : Centralizer Q)
variable {J : Type*} [Category* J] {K : J ⥤ C}

theorem post_pre {X Y Z : C} (f : X ⟶ Y) (g : (P Y).obj ⟶ Z) :
    (P X).part.post (P.map f ≫ g) = (tensoringLeft C).map f ≫ (P Y).part.post g := by
  ext A
  change (P X).part.app A ≫ Q.obj A ◁ (P.map f ≫ g) = f ▷ A ≫ _ ≫ _
  rw [whiskerLeft_comp,P.natural_assoc]

def testCocone (s : Cocone (K ⋙ P.functor)) : Cocone (K ⋙ tensoringLeft C) where
  pt := Q ⋙ tensorRight s.pt
  ι :=
    { app j := (P (K.obj j)).part.post (s.ι.app j)
      naturality i j f := by
        change (tensoringLeft C).map (K.map f) ≫ _ = _ ≫ 𝟙 _
        erw [← P.post_pre,comp_id]
        exact congrArg (P (K.obj i)).part.post (s.w f) }

def preserve {c : Cocone K} (t : IsColimit c) [PreservesColimit K (tensoringLeft C)] :
    IsColimit (P.functor.mapCocone c) where
  desc s := (P c.pt).desc ((isColimitOfPreserves (tensoringLeft C) t).desc (P.testCocone s))
  fac s j := by
    apply ((P (K.obj j)).bij _).injective
    erw [P.post_pre,show ∀ d, (P c.pt).part.post ((P c.pt).desc (N := s.pt) d) = d from
      fun d => ((P c.pt).equiv _).apply_symm_apply d]
    exact (isColimitOfPreserves (tensoringLeft C) t).fac (P.testCocone s) j
  uniq s f e := by
    apply ((P c.pt).bij _).injective
    erw [show ∀ d, (P c.pt).part.post ((P c.pt).desc (N := s.pt) d) = d from
      fun d => ((P c.pt).equiv _).apply_symm_apply d]
    apply (isColimitOfPreserves (tensoringLeft C) t).uniq (P.testCocone s)
    intro j
    erw [← P.post_pre,e j]
    rfl

instance preserves [RightRigidCategory C] (K : J ⥤ C) :
    PreservesColimit K P.functor where
  preserves t := by
    let := preservesColimit_of_evaluation (tensoringLeft C) K
      (fun A => inferInstanceAs (PreservesColimit K (tensorRight (A))))
    exact ⟨P.preserve t⟩

end CatLib.HopfDouble.Centralizer
