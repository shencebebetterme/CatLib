/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:09:24 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.ConductorEstimates
public import CatLib.FusionCategory.Sphericalization.SignedDimensionData
public import CatLib.FusionCategory.Indicators.TwistLevelField
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # The cyclotomic congruence data of the Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
    [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))]
local notation "L" => SimpleClass (Center (Cover sd))
local notation "p" => coverPivotal sd
local notation "r" => ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
local notation "D" => ∑ a : SimpleClass (Cover sd), pivotalDimension ℂ p (SimpleClass.rep a) ^ 2

/-- The action and its cyclotomic power convention from the congruence and Galois-symmetry theorem for the
normalized center representation. The cyclotomic field uses the same level
as the action on the simple basis. -/
structure CenterCyclotomicAction (N : ℕ) [NeZero N] extends CenterCongruenceAction sd N where
  power (u : (ZMod N)ˣ) : conjugation u (ZMod.stdAddChar (1 : ZMod N)) =
    ZMod.stdAddChar (1 : ZMod N)^(u : ZMod N).val

/-- Cyclotomicity of the normalized entries follows from the categorical
higher-indicator formula and the period of the upper generator. -/
theorem CenterCyclotomicAction.entries {N : ℕ} [NeZero N] (Q : CenterCyclotomicAction sd N) (i j : L) :
    (r).sMatrix ℂ i j / D ∈ ℚ⟮ZMod.stdAddChar (1 : ZMod N)⟯ := by
  let := coverFusionCategory sd
  apply normalized_sMatrix_mem_twistLevelField (C := Cover sd) (N := N) p (coverPivotal_spherical sd) r
    (centerBraidingTwist_induced p) _ (stdAddChar_one_primitive N) i j
  intro a
  have h := Q.matrices.upper_pow_level a
  change (twistScalar ℂ r a)⁻¹ ^ N=1 at h
  simpa using (congrArg Inv.inv h)


/-- Any field containing the normalized center matrix contains the
Frobenius–Perron dimension of the base. The positive cover character has
codegree twice that dimension and its inverse occurs as a matrix entry. -/
theorem perron_mem_of_center_entries (K : IntermediateField ℚ ℂ)
    (entries : ∀ i j : L, (r).sMatrix ℂ i j / D ∈ K) :
    (fusionGlobalFPDim (C:=C) ℂ:ℂ) ∈ K := by
  obtain ⟨f,hf⟩ := exists_positive_grothendieck_character (C:=Cover sd)
  let F := Complex.ofRealHom.comp f
  have cf : codegree F=2*(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←globalFPDim_twice sd,ModularDimension.globalFPDim_of_character f hf]
    simp [F,codegree]
  obtain ⟨B,A,_,_,_,_,_,h⟩ := exists_galois_sign_blocks sd
    (fun _ : Unit => RingEquiv.refl ℂ) (fun _ _ _ => rfl)
    (fun _ : Unit => F) (fun _ _ _ => rfl)
  have v := entries (B ()).val (A ()).val
  rw [(h () ()).1] at v
  change (codegree F)⁻¹∈K at v
  have mem := K.inv_mem v
  rw [inv_inv,cf] at mem
  have half := K.div_mem mem (show (2:ℂ)∈K from K.natCast_mem 2)
  convert half using 1
  ring

end CatLib.SelfDualSphericalization
