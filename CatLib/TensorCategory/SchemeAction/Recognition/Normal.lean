/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:44:55 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Criterion

/-! # The forgetful functor of an equivariantization is normal and dominant -/

@[expose] public section
noncomputable section
namespace CatLib.SchemeAction.Recognition
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct Bimonad
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra Abelian.hasFiniteBiproducts
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)

namespace Tests
variable (d : Tests k H D)
include d

theorem trivial (V : FiniteModuleRep k H) : IsSumOfTensorUnits (V ⊙ₗ 𝟙_ D) := by
  let e := Module.finBasis k (Module.Dual k V.V)
  let Y := fun _ : Fin (Module.finrank k (Module.Dual k V.V)) => 𝟙_ D
  let p : V ⊙ₗ 𝟙_ D ⟶ ⨁ Y := biproduct.lift fun i => d.single V (e i)
  have : Mono p := by
    constructor
    intro Z f g h
    let b := (Linear.leftComp k (𝟙_ D) f).comp (d.single V)
    apply (d.universal V Z b).unique
    · intro x; rfl
    have w (i) : f ≫ d.single V (e i) = g ≫ d.single V (e i) := by
      simpa only [p,assoc,biproduct.lift_π] using congrArg (· ≫ biproduct.π Y i) h
    have a : (Linear.leftComp k (𝟙_ D) g).comp (d.single V) = b :=
      e.ext fun i => (w i).symm
    exact LinearMap.congr_fun a
  exact IsSumOfTensorUnits.subobject k ⟨_,⟨Iso.refl _⟩⟩ p

end Tests

namespace Lift
variable (r : Lift k H F) [r.comparison.IsEquivalence] (a : L ⊣ F)
include a

section
omit [FiniteTensorCategory k C] [F.Monoidal] [F.Additive] [IsTensorFunctor k F]
  [r.comparison.IsEquivalence]

theorem free_eta (X : D) : (M).η.app X ≫ (r.free a).app X = a.unit.app X := by
  have e := (monadMap a (M).adj r.comparison r.overIso).app_η X
  change ((M).η.app X ≫ 𝟙 _) ≫ (r.free a).app X = a.unit.app X at e
  rwa [comp_id] at e

theorem free_mu (X : D) :
    (M).μ.app X ≫ (r.free a).app X =
      ((M).map ((r.free a).app X) ≫ (r.free a).app (a.toMonad.obj X)) ≫ a.toMonad.μ.app X := by
  have e := (monadMap a (M).adj r.comparison r.overIso).app_μ X
  change ((M).map (𝟙 _) ≫ (M).μ.app X) ≫ (r.free a).app X =
      ((M).map ((r.free a).app X) ≫ (r.free a).app (a.toMonad.obj X)) ≫ a.toMonad.μ.app X at e
  rwa [(M).map_id,id_comp] at e

end

include r in
theorem normal (d : Tests k H D) : IsNormalTensorFunctor F := by
  let := TensorFunctor.colimits k (F := F)
  apply (IsNormalTensorFunctor.iff_left k a).mpr
  exact (d.trivial (A)).iso (asIso ((r.free a).app (𝟙_ D)))

variable [LinearModuleCategory (FiniteModuleRep k H) D k]
include r in
omit [FiniteTensorCategory k C] [F.Monoidal] [F.Additive] [IsTensorFunctor k F] in
theorem dominant : DominantBySubobjects F := by
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)
  let := RingCategory.simpleUnit (C := FiniteModuleRep k H) k
  have nz : one k H ≠ 0 := by
    intro h
    have eq := unital (H := H) (1 : k)
    rw [h] at eq
    change (c) 0 = 1 at eq
    exact zero_ne_one ((map_zero _).symm.trans eq)
  let := mono_of_nonzero_from_simple nz
  intro X
  refine ⟨L.obj X,a.unit.app X,?_⟩
  rw [← r.free_eta a X]
  have : Mono ((M).η.app X) := by
    change Mono ((λₗ[FiniteModuleRep k H] X).inv ≫ (actionRight (FiniteModuleRep k H) X).map (one k H))
    infer_instance
  infer_instance

end Lift
end CatLib.SchemeAction.Recognition
