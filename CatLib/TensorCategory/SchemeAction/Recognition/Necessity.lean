/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:57:39 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Detect
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid
public import CatLib.TensorCategory.Module.ExactActionProjectives

/-! # Exactness and cocommutativity from equivariantization -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [MonoidalCategory C]
  [TensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)
open scoped Bimonad

/-- Necessity in Theorem 3.5. It suffices to compare the tensor constraint
at the cofree module. Even the full module tensor coherence is unnecessary
for this implication. -/
theorem necessary (r : Lift k H F) [r.comparison.IsEquivalence] (d : Tests k H D)
    (m : Preserves r d) (a : L ⊣ F) :
    letI := a.leftAdjointOplaxMonoidal
    PreservesFiniteLimits a.toMonad.toFunctor ∧ PreservesFiniteColimits a.toMonad.toFunctor ∧
      Bimonad.Cocommutative a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  let := CatLib.FiniteModuleRep.finiteRigid (k := k) (H := H)
  let i : (M).toFunctor ≅ a.toMonad.toFunctor := asIso (r.free a)
  have : PreservesFiniteLimits (M).toFunctor := (actionLeft_exact («M» := D) (A)).1
  have : PreservesFiniteColimits (M).toFunctor := (actionLeft_exact («M» := D) (A)).2
  refine ⟨preservesFiniteLimits_of_natIso i,preservesFiniteColimits_of_natIso i,fun x X => ?_⟩
  simpa only [left,right,Bimonad.Induced.l,Bimonad.Induced.r,assoc] using
    d.left_right i (m.free_unit a) (m.free_pair a) x X

end Recognition
end CatLib.SchemeAction
