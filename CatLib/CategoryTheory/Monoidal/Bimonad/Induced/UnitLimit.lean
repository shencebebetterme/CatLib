/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:51:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Coreflexive

/-! # The unit of a conservative monad as a coreflexive equalizer -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] (T : Monad C)

def UnitLimit : Prop := ∀ X, Nonempty (IsLimit
  (Fork.ofι (T.η.app X) (T.unit_naturality C (T.η.app X))))

theorem unit_pair (X : C) :
    IsCoreflexivePair (T.η.app (T.obj X)) (T.map (T.η.app X)) :=
  IsCoreflexivePair.mk' (T.μ.app X) (T.left_unit X) (T.right_unit X)

/-- Lemma 6.15. The fork splits after applying the monad. -/
theorem unit_limit [HasCoreflexiveEqualizers C] [T.toFunctor.ReflectsIsomorphisms]
    (p : PreservesCoreflexive T.toFunctor) : UnitLimit T := by
  intro X
  have := unit_pair T X
  have := p (T.η.app (T.obj X)) (T.map (T.η.app X))
  have := reflectsLimit_of_reflectsIsomorphisms
    (parallelPair (T.η.app (T.obj X)) (T.map (T.η.app X))) T.toFunctor
  refine ⟨isLimitOfIsLimitForkMap T.toFunctor _ ?_⟩
  refine Fork.IsLimit.mk' _ fun t => ⟨t.ι ≫ T.μ.app X,?_,?_⟩
  · change (t.ι ≫ T.μ.app X) ≫ T.map (T.η.app X) = t.ι
    rw [assoc,← T.mu_naturality C,← assoc,← t.condition,assoc,T.right_unit]
    exact comp_id _
  · intro m hm
    change m ≫ T.map (T.η.app X) = t.ι at hm
    rw [← hm,assoc,T.right_unit]
    exact (comp_id _).symm

end CatLib.Bimonad.Induced
