/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:37:40 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.LinearTransformations

/-! # Natural isomorphisms from their simple components -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (k : Type*) [Field k] [Linear k C] [Linear k D]
  (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X)
  (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

/-- On a split semisimple source, a family F(Sᵢ) ≅ G(Sᵢ) extends to a natural isomorphism F ≅ G. -/
def isoOfSimpleComponents (v : ∀ i : SimpleClass C, F.obj i.rep ≅ G.obj i.rep) : F ≅ G where
  hom := (componentsLinearEquiv k split ss F G).symm fun i => (v i).hom
  inv := (componentsLinearEquiv k split ss G F).symm fun i => (v i).inv
  hom_inv_id := by
    apply (componentsLinearEquiv k split ss F F).injective
    funext i
    change ((componentsLinearEquiv k split ss F G) ((componentsLinearEquiv k split ss F G).symm _)) i ≫
      ((componentsLinearEquiv k split ss G F) ((componentsLinearEquiv k split ss G F).symm _)) i = 𝟙 _
    simp
  inv_hom_id := by
    apply (componentsLinearEquiv k split ss G G).injective
    funext i
    change ((componentsLinearEquiv k split ss G F) ((componentsLinearEquiv k split ss G F).symm _)) i ≫
      ((componentsLinearEquiv k split ss F G) ((componentsLinearEquiv k split ss F G).symm _)) i = 𝟙 _
    simp

@[simp] theorem isoOfSimpleComponents_hom_app (v : ∀ i : SimpleClass C, F.obj i.rep ≅ G.obj i.rep)
    (i : SimpleClass C) : (isoOfSimpleComponents k split ss F G v).hom.app i.rep = (v i).hom :=
  congrFun ((componentsLinearEquiv k split ss F G).apply_symm_apply _) i

end CatLib.Semisimple
