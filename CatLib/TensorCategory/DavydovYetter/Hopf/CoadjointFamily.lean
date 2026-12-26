/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:13:21 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Coadjoint

/-! # The universal dinatural family of GHS (4.6)

Pair the output of the centralizer family with the displayed linear
functional on the test representation.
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
local notation "G" => dualModule k H
local notation "L" => freeFinite k (A)
local notation "a" => freeFiniteAdjunction k (A)
local notation "b" => Sigma.snd (cofreeAdjunction k H)
local notation "ι₀" => ofAlgebra k H
local notation "j₀" => ofReverse k H
local notation "Z" => CategoryTheory.Functor.obj (HopfDouble.Relative.free (T))
local notation "η₀" => HopfDouble.Relative.unit (T)
local notation "ρ₀" => fun X => FiniteModuleRep.ρ (CategoryTheory.Functor.obj (F) (Z X))
local notation "c" => coadjointIso k H

omit [FiniteDimensional k H] in
private theorem contract_orbit (S : C) (s : S.V) (p : Module.Dual k S.V)
    (E : Type u) [AddCommGroup E] [Module k E] (t : H ⊗[k] E) :
    contractLeft E p ((S.eval s).rTensor E t) = contractLeft E (p.comp (S.eval s)) t := by
  induction t with
  | tmul u v => rw [LinearMap.rTensor_tmul, contractLeft_tmul, contractLeft_tmul]; rfl
  | add t u ht hu => rw [map_add, map_add, map_add, ht, hu]

/-- The corresponding matrix coefficient sends `h` to `p(h·s)`. -/
def matrixEntry (S : C) (p : Module.Dual k S.V) (s : S.V) : A :=
  (show D from toConv (p.comp (S.eval s)))

omit [FiniteDimensional k H] in
theorem matrixEntry_apply (S : C) (p : Module.Dual k S.V) (s : S.V) (h : H) :
    (matrixEntry k H S p s).ofConv (Coopposite.of h) = p (S.ρ h s) := rfl

/-- GHS (4.6) on the actual universal family used to construct the central monad. -/
theorem coadjoint_family (X S : C) (x : X.V) (s : S.V) (p : Module.Dual k S.V) :
    contractLeft (Z X).1.V p ((((T) X).part.app S).hom.hom (x ⊗ₜ[k] s)) =
      (c) X (matrixEntry k H S p s ⊗ₜ[k] x) := by
  rw [← (T).unit_crossing, coadjoint_tmul, double_f, dualAction_apply]
  let R := (Y).obj (Z X)
  change contractLeft (Z X).1.V p
    ((R.2.β S).hom.hom.hom ((η₀ X).hom.hom x ⊗ₜ[k] s)) = _
  erw [beta_apply k H R S, contract_orbit]
  rfl

/-- The unit coefficient carries the character given by evaluation at one. -/
theorem coadjoint_trivial (f : A) (x : k) :
    ((T).counit (𝟙_ (X₀))).hom.hom ((c) (𝟙_ (C)) (f ⊗ₜ[k] x)) =
      f.ofConv (Coopposite.of (1 : H)) * x := by
  erw [coadjoint_counit k H (𝟙_ (X₀)), double_f, dualAction_apply]
  change contractLeft k (show H →ₗ[k] k from f.ofConv)
    ((TensorProduct.rid k H).symm (TensorProduct.lid k H (x ⊗ₜ[k] (1 : H)))) = _
  rw [TensorProduct.lid_tmul, TensorProduct.rid_symm_apply, contractLeft_tmul,
    map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  rfl

end CatLib.DavydovYetter.Hopf
