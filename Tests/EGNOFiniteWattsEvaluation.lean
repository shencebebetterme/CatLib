/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:41:21 +08:00
-/
import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation

/-! EGNO 2.5.4. The functor on right exact endofunctors and its inverse on morphisms. -/

open CategoryTheory CatLib CatLib.FiniteEilenbergWatts
open scoped ModuleCat

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A] [IsNoetherianRing A]

noncomputable example : RightExactLinearFunctor k (FGModuleCat.{u} A) (FGModuleCat.{u} A) ⥤
    FiniteBimodule k A := evaluation k A

example : (evaluation k A).Full := inferInstance
example : (evaluation k A).Faithful := inferInstance

example (F : RightExactEnd k A) (a : Aᵐᵒᵖ) :
    (((evaluation k A).obj F).action a).asHom = F.obj.map (regularEnd A a).asHom := rfl

example (F G : RightExactEnd k A) (p : (evaluation k A).obj F ⟶ (evaluation k A).obj G) :
    ∃! α : F ⟶ G, α.hom.app (regular A) = p.hom := by
  obtain ⟨α, h, uniq⟩ := existsUnique_extension k A p
  exact ⟨α, congrArg FiniteBimodule.Hom.hom h, fun β eq => uniq β (FiniteBimodule.hom_ext eq)⟩

#print axioms CatLib.TensorPresentation.natTrans_ext
#print axioms CatLib.TensorPresentation.existsUnique_natTrans
#print axioms CatLib.FiniteEilenbergWatts.evaluation
#print axioms CatLib.FiniteEilenbergWatts.existsUnique_extension
#print axioms CatLib.FiniteEilenbergWatts.evaluationFullyFaithful
#print axioms CatLib.FiniteEilenbergWatts.evaluation_full
#print axioms CatLib.FiniteEilenbergWatts.evaluation_faithful
