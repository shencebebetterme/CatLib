/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:31:03 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.RestrictionSquare
public import CatLib.HopfAlgebra.FiniteModuleRep.RestrictionExact
public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.Exterior.Finite
public import CatLib.CategoryTheory.Homological.Bar.ChangeBase

/-! # Relative Ext across the equivalence with internal modules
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
variable {A B : FiniteModuleRep k H} [MonObj A] [MonObj B]
  {D E : Type*} [Ring D] [Algebra k D] [Ring E] [Algebra k E]
  (s : SmashProductPresentation A D) (t : SmashProductPresentation B E)
  (f : A ⟶ B) [IsMonHom f]
local notation "F" => FiniteModuleRep.restrict k (map s t f)
local notation "G" => LeftActionModules.restrictScalars f
local notation "L" => leftActionMonad (C) A
local notation "R" => FiniteModuleRep.restrict k s.right
open Bar
local instance smashRigid : RigidCategory (FiniteModuleRep k H) :=
  rigidCategory (finite_antipode_bijective k H)

instance toInternal_additive : s.toInternal.Additive where
  map_add := Monad.Algebra.Hom.ext rfl

instance toInternal_linear : s.toInternal.Linear k where
  map_smul _ _ := Monad.Algebra.Hom.ext rfl

/-- Induction along the copy of `H` in the smash product. -/
def induce : (C) ⥤ FiniteModuleRep k D := (L).free ⋙ s.moduleEquivalence.inverse

def adjunction : s.induce ⊣ (R) :=
  Bar.changeAdjunction (L).adj CategoryTheory.Equivalence.refl s.moduleEquivalence
    s.forgetIso

variable (V W : LeftActionModules (FiniteModuleRep k H) A) (n : ℕ)

/-- Relative Ext over `A # H` with respect to `H`. -/
def extEquiv :
    relativeExt s.adjunction (s.extend V) k (s.extend W) n ≃ₗ[k]
      relativeExt (L).adj V k W n := by
  let : s.moduleEquivalence.functor.Additive := inferInstanceAs s.toInternal.Additive
  let : s.moduleEquivalence.functor.Linear k := inferInstanceAs (s.toInternal.Linear k)
  exact ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (equivalentIso s.adjunction (L).adj s.moduleEquivalence s.forgetIso k _ _
      (s.extendIso V) (s.extendIso W))).toLinearEquiv

end CatLib.SmashProductPresentation
