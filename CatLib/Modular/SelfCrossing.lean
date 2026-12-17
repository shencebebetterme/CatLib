/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:56:38 +08:00
-/
module

public import CatLib.Modular.HopfLinkCharacters
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.Modular.FusionTraceInteger
public import CatLib.FusionCategory.Center.MultiplicityTrace

/-! # Self-crossing traces and the twist

The partial ribbon trace of a positive self-crossing is the twist.
On each fusion channel the twist times the crossing squares to the
output twist. This gives integral traces after division by a square root.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (r : RibbonStructure C) (i j : SimpleClass C)
local notation "t" => twistScalar k r

theorem partialRight_self_braiding :
    pivotalPartialRight r.toBraidingTwist.toPivotal (β_ i.rep i.rep).hom = t i • 𝟙 i.rep := by
  let X := i.rep
  let Y := (Xᘁ : C)
  have e : pivotalCap r.toBraidingTwist.toPivotal X = t i • ((β_ X Y).hom ≫ ε_ X Y) := by
    change (r.θ.hom.app i.rep ≫ (drinfeldIso X).hom) ▷ Y ≫ ε_ Y _ = _
    rw [← twistScalar_smul_id k r i]
    simp only [Linear.smul_comp, MonoidalLinear.smul_whiskerRight]
    change t i • ((𝟙 X ≫ (drinfeldIso X).hom) ▷ Y ≫ ε_ Y _) = _
    rw [Category.id_comp]
    exact congrArg (t i • ·) (drinfeldIso_evaluation X)
  have hex := braiding_tensor_right_hom_assoc X X Y ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom)
  simp only [Iso.inv_hom_id_assoc] at hex
  change pivotalPartialRight _ (β_ X X).hom = _
  rw [pivotalPartialRight, e, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  simp only [Linear.comp_smul]
  rw [whiskerLeft_comp, Category.assoc (X ◁ (β_ X Y).hom), ← hex,
    braiding_naturality_right_assoc, braiding_tensorUnit_right,
    ExactPairing.evaluation_coevaluation_assoc]
  simp [X]

theorem ribbonTrace_self_braiding :
    ribbonTrace k r (i.rep ⊗ i.rep) (β_ i.rep i.rep).hom =
      t i * ribbonSimpleDimensionOver k r i := by
  rw [ribbonTrace_partialRight_over, partialRight_self_braiding, map_smul,
    ribbonTrace_id_eq_ribbonSimpleDimensionOver, smul_eq_mul]

/-- Normalize the crossing by the twist of the input strand. -/
def channelCrossing : Module.End k (j.rep ⟶ i.rep ⊗ i.rep) :=
  Linear.rightComp k j.rep (t i • (β_ i.rep i.rep).hom)

theorem channelCrossing_sq (f : j.rep ⟶ i.rep ⊗ i.rep) :
    channelCrossing k r i j (channelCrossing k r i j f) = t j • f := by
  have nat := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app (i.rep ⊗ i.rep) = r.θ.hom.app j.rep ≫ f at nat
  rw [r.tensor, ← twistScalar_smul_id k r i, ← twistScalar_smul_id k r j] at nat
  change (f ≫ (t i • (β_ i.rep i.rep).hom)) ≫ (t i • (β_ i.rep i.rep).hom) = _
  simpa [MonoidalCategory.tensorHom_def, Linear.comp_smul, Linear.smul_comp,
    Category.assoc, doubleBraiding] using nat

theorem channelCrossing_trace {u : k} (hu : u ^ 2 = t j) (nz : u ≠ 0) :
    ∃ n : ℤ, (n : k) * u = LinearMap.trace k _ (channelCrossing k r i j) := by
  let T := channelCrossing k r i j
  have inv : Function.Involutive (u⁻¹ • T) := by
    intro f
    change u⁻¹ • T (u⁻¹ • T f) = f
    rw [map_smul, smul_smul, ← sq, inv_pow, hu, channelCrossing_sq]
    rw [inv_smul_smul₀ (by rw [← hu]; exact pow_ne_zero 2 nz)]
  obtain ⟨n,e⟩ := BraidedFusionTrace.trace_int_of_involutive k _ inv
  rw [map_smul, smul_eq_mul] at e
  exact ⟨n, by rw [e, mul_comm _ u, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]⟩

theorem twist_sq_dimension [Fintype (SimpleClass C)] :
    t i ^ 2 * ribbonSimpleDimensionOver k r i =
      ∑ j : SimpleClass C, ribbonSimpleDimensionOver k r j *
        LinearMap.trace k _ (channelCrossing k r i j) := by
  rw [sq, mul_assoc, ← ribbonTrace_self_braiding, ← smul_eq_mul, ← map_smul,
    ribbonTrace_eq_sum_multiplicity_trace]
  simp only [ribbonTrace_id_eq_ribbonSimpleDimensionOver, channelCrossing]

end CatLib.FusionCenter
