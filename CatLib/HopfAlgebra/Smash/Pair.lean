/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:31:47 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.Smash.Adjunction
public import CatLib.HopfAlgebra.Smash.Canonical

/-! # Ext over the smash product of a braided tensor product
-/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open FiniteModuleRep MonObj
open scoped ModuleCat
local notation "C" => FiniteModuleRep k H

open LeftActionModules LeftActionModules.Braided
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
variable [BraidedCategory (FiniteModuleRep k H)]
  {A B : FiniteModuleRep k H} [MonObj A] [MonObj B]
  {D E G : Type*} [Ring D] [Algebra k D] [Ring E] [Algebra k E] [Ring G] [Algebra k G]
  (s : SmashProductPresentation A D) (t : SmashProductPresentation B E)
  (w : SmashProductPresentation (A ⊗ B) G)
local notation "j" => Mon.Hom.hom (second A B)
local notation "F" => FiniteModuleRep.restrict k (map t w (j))
local notation "R" => LeftActionModules.Braided.induction A B
local notation "a" => LeftActionModules.Braided.adjunction A B
local notation "M" => LeftActionModules (C) (A ⊗ B)
local notation "N" => LeftActionModules (C) B
open Bar
attribute [local instance] LeftActionModules.rightAction

/-- The change-of-rings adjunction for `B # H → (A ⊗ B) # H`. -/
def pairAdjunction :
    (t.toInternal ⋙ R) ⋙ w.moduleEquivalence.inverse ⊣ (F) :=
  changeAdjunction (a) t.moduleEquivalence w.moduleEquivalence (square t w (j))

def pairExt (V W : M) (n : ℕ) :
    relativeExt (pairAdjunction t w) (w.extend V) k (w.extend W) n ≃ₗ[k]
      relativeExt (a) V k W n := by
  let : w.moduleEquivalence.functor.Additive := inferInstanceAs w.toInternal.Additive
  let : w.moduleEquivalence.functor.Linear k := inferInstanceAs (w.toInternal.Linear k)
  exact ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (changeBothIso (a) t.moduleEquivalence w.moduleEquivalence
      (square t w (j)) (pairAdjunction t w) k _ _ (w.extendIso V) (w.extendIso W))).toLinearEquiv

variable (V V' : LeftActionModules (FiniteModuleRep k H) A)
  {W W' : LeftActionModules (FiniteModuleRep k H) B}

/-- FGS Remark 3.11, using the actual algebras and the inclusion obtained
from the second factor. This holds for all smash-product presentations. -/
def smashExt {Z : C} (h : ModuleInternalHom (C) W W' Z) (n : ℕ) :
    relativeExt (pairAdjunction t w) (w.extend ((product A B).obj (V,W))) k
      (w.extend ((product A B).obj (V',W'))) n ≃ₗ[k]
        relativeExt s.adjunction (s.extend V) k (s.extend (V' ⊙ᵣ Z)) n :=
  (pairExt t w _ _ n).trans ((productExt A B k h V V' n).trans
    (s.extEquiv V (V' ⊙ᵣ Z) n).symm)

/-- A concrete statement without a representability premise. -/
def smashExtFinite (W W' : N) (n : ℕ) :
    letI := finiteTensorCategory (finite_antipode_bijective k H)
    relativeExt (pairAdjunction t w) (w.extend ((product A B).obj (V,W))) k
      (w.extend ((product A B).obj (V',W'))) n ≃ₗ[k]
        relativeExt s.adjunction (s.extend V) k
          (s.extend (V' ⊙ᵣ (internalHom_exists B k W W').choose)) n := by
  let := finiteTensorCategory (finite_antipode_bijective k H)
  exact smashExt s t w V V' (internalHom_exists B k W W').choose_spec.some n

end CatLib.SmashProductPresentation
