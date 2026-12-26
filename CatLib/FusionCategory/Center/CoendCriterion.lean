/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:16:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.NondegenerateFusion
public import CatLib.TensorCategory.Center.CoendPairing
public import CatLib.TensorCategory.Center.FiniteProducts
public import CatLib.TensorCategory.Distinguished.FactorizableUnimodular

/-! # Tests for unimodularity and modularity from the canonical Hopf pairing -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits FusionCenter
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]

/-- An injective map from elements to forms on the coend implies
unimodularity. The Deligne product is constructed inside the proof. -/
theorem FusionCenter.isUnimodular_of_injective_pairingMap [FiniteTensorCategory k C]
    [BraidedCategory C] [HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C))]
    (h : Function.Injective (pairingMap (coendPairing C))) : IsUnimodularCategory C := by
  obtain ⟨P,_,_,_,_,⟨T⟩⟩ := exists_finiteAbelianDeligne.{u,u+1} k C C
  exact isUnimodular_of_isFactorizable k C T
    (factorizable_of_trivialMuger k C T (isMugerNondegenerate_of_injective_pairingMap k h))

section Fusion
variable [BraidedFusionCategory k C] (r : RibbonStructure C)

/-- Nonsingularity of the S-matrix is equivalent to invertibility of the
coend pairing in any characteristic. -/
theorem RibbonStructure.isModular_iff_isIso_pairingTranspose
    [HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C))] :
    r.IsModular k ↔ IsIso (pairingTranspose (coendPairing C)) :=
  (r.isModular_iff_trivialMuger k).trans (isIso_pairingTranspose_iff_muger k).symm

/-- A test for modularity on morphisms from the unit alone. -/
theorem RibbonStructure.isModular_iff_injective_pairingMap
    [HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C))] :
    r.IsModular k ↔ Function.Injective (pairingMap (coendPairing C)) :=
  ⟨fun h => (bijective_pairingMap_of_isIso
    ((r.isModular_iff_isIso_pairingTranspose k).mp h)).injective,
    fun h => (r.isModular_iff_trivialMuger k).mpr (isMugerNondegenerate_of_injective_pairingMap k h)⟩

/-- For every Deligne square, the center lift is an equivalence exactly
when the ribbon structure is modular. -/
theorem RibbonStructure.isModular_iff_isFactorizable
    {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C C P) :
    r.IsModular k ↔ IsFactorizable k C T := by
  let := hasCoend_of_finiteTensor k C
  exact (r.isModular_iff_isIso_pairingTranspose k).trans
    (isFactorizable_iff_isIso_pairingTranspose k T).symm
end Fusion

end CatLib
