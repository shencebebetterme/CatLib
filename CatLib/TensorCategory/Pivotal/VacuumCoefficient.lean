/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:54:26 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.CategoryTheory.Semisimple.Fusion

/-! # The vacuum coefficient of a self-dual simple

A split copy of the unit in the tensor square need not be normalized
as a duality pairing. The vacuum-to-vacuum entry of the associator is
reciprocal to the trace of a self-pairing, with no choice of pivotal
structure and no positivity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [FusionCategory k C] {X : C} [Simple X]

theorem pairingTrace_mul_vacuum (p : ExactPairing X X) (u : Retract (𝟙_ C) (X ⊗ X)) {b : k}
    (vac : (ρ_ X).inv ≫ X ◁ u.i ≫ (α_ X X X).inv ≫ u.r ▷ X ≫ (λ_ X).hom = b • 𝟙 X) :
    pairingTrace k p p * b = 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : ExactPairing X X := p
  have ni : u.i ≠ 0 := by
    intro z
    exact id_nonzero (𝟙_ C) (by simpa [z] using u.retract.symm)
  have nr : u.r ≠ 0 := by
    intro z
    exact id_nonzero (𝟙_ C) (by simpa [z] using u.retract.symm)
  have d := Semisimple.finrank_unit_hom_tensor_of_simple (k := k) X X
  have d' : Module.finrank k (X ⊗ X ⟶ 𝟙_ C) = 1 := by
    rw [Semisimple.finrank_tensor_hom_unit (k := k), ← Semisimple.finrank_unit_hom_tensor
      (k := k) X X,d]
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' u.i ni).mp d (η_ X X)
  obtain ⟨s,hs⟩ := (finrank_eq_one_iff_of_nonzero' u.r nr).mp d' (ε_ X X)
  have val : pairingTrace k p p = r*s := by
    rw [pairingTrace_eq_iff]
    change η_ X X ≫ ε_ X X = _
    rw [← hr,← hs,Linear.smul_comp,Linear.comp_smul,u.retract,mul_smul]
  have zig : (ρ_ X).inv ≫ X ◁ η_ X X ≫ (α_ X X X).inv ≫
      ε_ X X ▷ X ≫ (λ_ X).hom = 𝟙 X := by
    rw [ExactPairing.coevaluation_evaluation_assoc]
    simp
  simp only [← hr,← hs,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp,Linear.comp_smul,vac] at zig
  apply smul_left_injective k (id_nonzero X)
  dsimp only
  rw [val,mul_comm r s,mul_smul,mul_smul,one_smul]
  exact zig

end CatLib.FusionCenter
