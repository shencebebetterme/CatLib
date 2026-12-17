/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:15:10 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairProduct
public import CatLib.FusionCategory.ModularHeight.IsingPairSplit

/-! # Condensation of the diagonal Ising boson -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C}

theorem twist_biprod {S T : C} {a : ℂ}
    (hx : r.θ.hom.app S = a • 𝟙 S) (hy : r.θ.hom.app T = a • 𝟙 T) :
    r.θ.hom.app (S ⊞ T) = a • 𝟙 _ := by
  apply biprod.hom_ext'
  · have e := r.θ.hom.naturality (biprod.inl : S ⟶ S ⊞ T)
    simpa only [hx, Linear.comp_smul, Linear.smul_comp, Functor.id_map, Functor.id_obj,
      Category.id_comp, Category.comp_id] using e
  · have e := r.θ.hom.naturality (biprod.inr : T ⟶ S ⊞ T)
    simpa only [hy, Linear.comp_smul, Linear.smul_comp, Functor.id_map, Functor.id_obj,
      Category.id_comp, Category.comp_id] using e

namespace PairData
variable {Z : Witt.Model ℂ} (P : PairData Z)

abbrev J := P.f ⊗ P.g
abbrev A := (𝟙_ Z.C) ⊞ P.J

def square : P.J ⊗ P.J ≅ 𝟙_ Z.C := (P.hf.tensor_square P.hg).some

theorem invertible : IsTensorInvertible P.J := P.hf.invertible.tensor P.hg.invertible

@[instance_reducible] def algebra : MonObj P.A :=
  BosonAlgebra.algebra P.square (P.hf.boson P.hg P.central)

attribute [local instance] algebra

theorem connected : IsConnectedEtaleAlgebraObject ℂ P.A := by
  let := FusionCategory.simpleUnit (C := Z.C) ℂ
  let := P.invertible.simple
  exact BosonAlgebra.connectedEtale P.square (P.hf.boson P.hg P.central) P.ne

theorem commutative : IsCommMonObj P.A := P.connected.1.1

attribute [local instance] commutative

abbrev Q := Z.condense P.A P.connected

abbrev fusion : BraidedFusionCategory ℂ (LocalModules P.A) :=
  LocalModules.braidedFusion ℂ P.A P.connected

attribute [local instance] fusion

abbrev rigid : RigidCategory (LocalModules P.A) := P.fusion.rigid

attribute [local instance] rigid

theorem size : fusionFPDim ℂ P.A = 2 := by
  let := FusionCategory.simpleUnit (C := Z.C) ℂ
  let := P.invertible.simple
  have d : fusionFPDim ℂ P.J = 1 := (fusionFPDim_iso ℂ (SimpleClass.repOfIso P.J)).symm.trans
    (fusionFPDim_rep_of_invertible ℂ (.of P.J) (P.invertible.of_iso (SimpleClass.repOfIso P.J).symm))
  let := SimpleClass.fintype ℂ Z.C
  have e : fusionFPDim ℂ P.A = fusionFPDim ℂ (𝟙_ Z.C) + fusionFPDim ℂ P.J :=
    fusionFPDim_bicone ℂ (BinaryBiproduct.bicone _ _) biprod.total
  rw [e, d, fusionFPDim_unit]
  norm_num

theorem local_dim : fusionGlobalFPDim (C := P.Q.C) ℂ = 4 := by
  have h := LocalModules.globalFPDim ℂ P.A P.connected Z.nd
  rw [P.dim,P.size] at h
  exact h.trans (by norm_num)

def double_spin : P.S ⊗ P.A ≅ P.S ⊞ P.S :=
  (tensorLeft P.S).mapBiprod (𝟙_ Z.C) P.J ≪≫ biprod.mapIso (ρ_ P.S) P.fixed.some

/-- The twist on the tensor product agrees with the product twist since
the fixed spin receives the same scalar on both copies. -/
theorem central_spin : Centralizes P.S P.A := by
  have e := twist_iso P.double_spin (twist_biprod P.spin P.spin)
  rw [P.r.tensor, P.positive.twist_eq_id P.connected, P.spin, tensorHom_id,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul] at e
  have nz : Ising.ζ ^ 2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  exact smul_right_injective _ nz (by simpa using e)

theorem spin_pair :
    ∃ i j : SimpleClass (LocalModules P.A), i ≠ j ∧
      Nonempty (i.rep.obj.A ≅ P.S) ∧ Nonempty (j.rep.obj.A ≅ P.S) := by
  let := P.simple
  exact split_local P.A P.connected P.S P.central_spin P.double_spin

def fermion := freeLocal P.A (P.hf.centralizes_algebra P.central)

theorem invertible_fermion : IsTensorInvertible P.fermion :=
  freeLocal_invertible P.A _ P.hf.invertible

def fermionIso : P.fermion.obj.A ≅ P.f ⊞ P.g :=
  (tensorLeft P.f).mapBiprod (𝟙_ Z.C) P.J ≪≫ biprod.mapIso (ρ_ P.f)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso P.hf.square.some P.g ≪≫ λ_ P.g)

def localRibbon : RibbonStructure P.Q.C :=
  LocalModules.ribbon ℂ P.A P.connected P.r (P.positive.twist_eq_id P.connected)

theorem local_positive : PositiveRibbon P.localRibbon :=
  LocalModules.positiveRibbon P.A P.connected P.positive

theorem local_twist (Y : LocalModules P.A) {a : ℂ} (e : P.r.θ.hom.app Y.obj.A = a • 𝟙 _) :
    P.localRibbon.θ.hom.app Y = a • 𝟙 Y := by
  apply (LocalModules.forget P.A).map_injective
  rw [Functor.map_smul]
  exact e

end PairData
end CatLib.ModularHeight
