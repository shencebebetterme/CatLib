/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:42:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Equations

/-! # Proposition 5.2, universal integrals of a bimonad -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

variable (T) [RigidCategory C]

/-- The pointwise characterization of the universal right integral. -/
def RightLimit {K : C ⥤ C} (v : T.toFunctor ⟶ K) :=
  ∀ X : C, ∃ e : ((v.app X)ᘁ) ≫ leftOn T X = ((v.app X)ᘁ) ≫ LeftModule.unitMap T ((T.obj X)ᘁ),
    Nonempty (IsLimit (Fork.ofι _ e))

theorem right_exists
    (h : ∀ X, HasEqualizer (leftOn T X) (LeftModule.unitMap T ((T.obj X)ᘁ))) :
    ∃ (I : C ⥤ C) (v : T.toFunctor ⟶ I), Universal (Right T) v ∧ RightLimit T v := by
  let s : ∀ X, Solution (IsRight T (X := X)) := fun X =>
    ofFork (rightEquiv C) (fun f => test_right T f) (equalizerIsEqualizer (leftOn T X) (LeftModule.unitMap T ((T.obj X)ᘁ)))
  refine ⟨_,Solution.solution (T := T.toFunctor) s (pre_right T),
    Solution.universal s (pre_right T),fun X => ?_⟩
  exact ⟨_,⟨converted_limit (rightEquiv C) (equalizerIsEqualizer (leftOn T X) (LeftModule.unitMap T ((T.obj X)ᘁ)))⟩⟩


/-- The pointwise characterization of the universal left integral. -/
def LeftLimit {K : C ⥤ C} (v : T.toFunctor ⟶ K) :=
  ∀ X : C, ∃ e : (ᘁ(v.app X)) ≫ rightOn T X = (ᘁ(v.app X)) ≫ trivial T (ᘁ(T.obj X)),
    Nonempty (IsLimit (Fork.ofι _ e))

theorem left_exists
    (h : ∀ X, HasEqualizer (rightOn T X) (trivial T (ᘁ(T.obj X)))) :
    ∃ (I : C ⥤ C) (v : T.toFunctor ⟶ I), Universal (Left T) v ∧ LeftLimit T v := by
  let s : ∀ X, Solution (IsLeft T (X := X)) := fun X =>
    ofFork (leftEquiv C) (fun f => test_left T f) (equalizerIsEqualizer (rightOn T X) (trivial T (ᘁ(T.obj X))))
  refine ⟨_,Solution.solution (T := T.toFunctor) s (pre_left T),
    Solution.universal s (pre_left T),fun X => ?_⟩
  exact ⟨_,⟨converted_limit (leftEquiv C) (equalizerIsEqualizer (rightOn T X) (trivial T (ᘁ(T.obj X))))⟩⟩

end CatLib.Bimonad.Integral
