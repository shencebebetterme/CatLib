/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:10:18 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleCross
public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleEmbedding
public import CatLib.TensorCategory.DavydovYetter.Hopf.CoregularIso
public import CatLib.HopfAlgebra.FiniteModuleRep.RestrictionExact

/-! # The double representation of a relative central object

GHS Proposition 4.2, including the effects of both restriction functors.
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

/-- The equivalence with representations of the double in dual-first order. -/
def doubleEquivalence : (X₀) ≌ (Y₀) :=
  (RelativeCenter.equivIdentity (C)).symm.trans (QuantumDouble.comparison k H).asEquivalence

local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)

instance : (F).Additive where
  map_add := by intros; rfl

instance : (F).Linear k where
  map_smul := by intros; rfl

/-- Restriction to the original Hopf algebra just forgets the crossing. -/
def doubleForget :
    (F) ⋙ (V) ≅ RelativeCenter.forget (𝟭 (C)) :=
  NatIso.ofComponents (fun X => FiniteModuleRep.isoMk (Iso.refl X.1.V)
    (fun _ _ => rfl)) (by intros; rfl)

theorem double_h (Z : X₀) (h : H) (z : Z.1.V) :
    ((F).obj Z).ρ (ofAlgebra k H h) z = Z.1.ρ h z := rfl

omit [FiniteDimensional k H] in
theorem contract_eq (M : Type u) [AddCommGroup M] [Module k M] (f : Module.Dual k H)
    (t : H ⊗[k] M) :
    QuantumDouble.contract k H M f t = contractLeft M f t := by
  induction t with
  | tmul x y => rw [contract_tmul, contractLeft_tmul]
  | add t u ht hu => rw [map_add, map_add, ht, hu]

/-- Restriction to the dual algebra means contracting the half-braiding
with the functional, without an additional antipode. -/
theorem double_f (Z : X₀) (f : A) (z : Z.1.V) :
    ((F).obj Z).ρ (ofReverse k H f) z =
      dualAction k H ((Y).obj Z) f z := by
  let N := (RelativeCenter.equivIdentity (C)).inverse.obj Z
  change QuantumDouble.contract k H N.1.V
    (dualCopAntipode k H (dualAntipode k H (show D from f))).ofConv
      (QuantumDouble.coaction k H N z) = _
  rw [dualCopAntipode, LinearEquiv.symm_apply_apply, contract_eq, dualAction_apply]
  rfl

/-- Formula (4.9). -/
theorem double_action (Z : X₀) (f : A) (h : H) (z : Z.1.V) :
    ((F).obj Z).ρ (doubleSpace k H (f ⊗ₜ[k] h)) z =
      dualAction k H ((Y).obj Z) f (Z.1.ρ h z) := by
  rw [doubleSpace_tmul, map_mul, Module.End.mul_apply]
  exact double_f k H Z f (Z.1.ρ h z)

end CatLib.DavydovYetter.Hopf
