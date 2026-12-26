/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:10:55 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleRepresentation

/-! # Restriction of the double to the opposite convolution dual
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "C" => FiniteModuleRep k H
local notation "X₀" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "Y₀" => FiniteModuleRep k (reconstructed k H)
local notation "Z₀" => FiniteModuleRep k (ReverseDual k H)
local notation "U" => forgetFinite k H
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "W" => FiniteModuleRep.restrict k (ofReverse k H)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "N" => CategoryTheory.Equivalence.functor (moduleEquivalence k H)
local notation "M" => RelativeCenter (forgetFinite k H)

/-- The concrete representation associated to a relative central object
by contracting its coaction. -/
def dualModule : M ⥤ Z₀ where
  obj Z := { «V» := Z.1.obj, ρ := dualAction k H Z }
  map g := ⟨g.f.hom, dualAction_comm k H g⟩

local notation "G" => dualModule k H

instance : (G).Additive where
  map_add := by intros; rfl

instance : (G).Linear k where
  map_smul := by intros; rfl

/-- Applying the contraction construction to the relative crossing of
a dual representation recovers the representation. -/
def recoverModule : (N) ⋙ (G) ≅ 𝟭 (Z₀) :=
  NatIso.ofComponents (fun X => FiniteModuleRep.isoMk (moduleSpace k H X).toModuleIso
    (by
      intro f x
      change moduleSpace k H X (dualAction k H ((N).obj X) f x) = X.ρ f _
      rw [dualAction_apply]
      exact module_action k H X f x)) (by intros; rfl)

instance : (G).IsEquivalence := by
  have : ((N) ⋙ (G)).IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_of_iso (recoverModule k H).symm
  exact CategoryTheory.Functor.isEquivalence_of_comp_left (N) (G)

/-- The underlying vector space and all linear maps are unchanged. -/
def dualModuleForget : RelativeCenter.forget (U) ≅ (G) ⋙ forgetFinite k (A) :=
  NatIso.ofComponents (fun X => Iso.refl X.1) (by intros; rfl)

/-- Restricting the action on a double representation to the GHS dual is
the same as applying the forgetful functor to its ordinary half-braiding. -/
def doubleDualIso : (F) ⋙ (W) ≅ (Y) ⋙ (G) :=
  NatIso.ofComponents (fun Z => FiniteModuleRep.isoMk (Iso.refl Z.1.V)
    (double_f k H Z)) (by intros; rfl)

end CatLib.DavydovYetter.Hopf
