/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 00:07:39 +08:00
-/
import CatLib.CategoryTheory.Linear.EilenbergWatts.Evaluation

/-! Evaluation and extension of transformations precede the inverse tensor functor. -/

assert_not_exists CatLib.ModuleEilenbergWatts.tensorFunctor
  CatLib.ModuleEilenbergWatts.relativePair

open CategoryTheory Limits CatLib.ModuleEilenbergWatts

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

example : (evaluation k A).Full := inferInstance
example : (evaluation k A).Faithful := inferInstance
example : (evaluation k A).Linear k := inferInstance

example (F : RightExactEnd k A) : PreservesColimits F.obj :=
  rightExactEnd_preserves k A F

example (F G : RightExactEnd k A) (p : (evaluation k A).obj F ⟶ (evaluation k A).obj G) :
    ∃! α : F ⟶ G, α.hom.app (regular A) = p.hom := by
  obtain ⟨α, h, uniq⟩ := existsUnique_extension k A p
  exact ⟨α, congrArg CentralBimodule.Hom.hom h, fun β eq => uniq β (CentralBimodule.hom_ext eq)⟩

#print axioms preservesColimits
#print axioms evaluationFullyFaithful
#print axioms existsUnique_extension
