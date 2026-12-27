/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:26:09 +08:00
-/
module

public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.CategoryTheory.Semisimple.Fusion

/-! # The vacuum line of a handlebody

Projection to the tensor-unit channel gives a nonzero coevaluation.
A retraction on one handle then yields retractions for all tensor powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

omit [IsAlgClosed k] in
theorem handleCoevaluation_ne_zero (j : Fin (Fintype.card (SimpleClass C))) :
    handleCoevaluation k j ≠ 0 := by
  let i := (Fintype.equivFin (SimpleClass C)).symm j
  let := simple_rightDual k i.rep
  let e : (fusionDualClass k i).rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
  change η_ i.rep i.repᘁ ≫ i.rep ◁ e.inv ≠ 0
  rw [Ne, ← cancel_mono (i.rep ◁ e.hom)]
  simpa using Semisimple.coevaluation_ne_zero i.rep i.repᘁ (id_nonzero _)

theorem handleVacuum_ne_zero : handleVacuum (C := C) k ≠ 0 := by
  intro h
  apply handleCoevaluation_ne_zero (C := C) k (Fintype.equivFin _ (fusionUnitClass k))
  rw [← handleVacuum_π_unit, h, zero_comp]

/-- The vacuum spans a copy of the tensor unit inside each handle power. -/
theorem handlebodyState_split (g : ℕ) :
    ∃ r, handlebodyState (C := C) k g ≫ r = 𝟙 (𝟙_ C) := by
  induction g with
  | zero => exact ⟨𝟙 _, Category.id_comp _⟩
  | succ g ih =>
    obtain ⟨r, hr⟩ := ih
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    have := IsMultifusionCategory.schur k (C := C)
    obtain ⟨p, hp⟩ := HasSchurDecomposition.exists_retraction_of_simple
      (handleVacuum_ne_zero (C := C) k)
    refine ⟨(p ⊗ₘ r) ≫ (λ_ _).hom, ?_⟩
    simp [handlebodyState, tensorHom_comp_tensorHom_assoc, hp, hr]

theorem handlebodyState_ne_zero (g : ℕ) : handlebodyState (C := C) k g ≠ 0 := by
  obtain ⟨r, hr⟩ := handlebodyState_split (C := C) k g
  intro h
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact id_nonzero (𝟙_ C) (by rw [← hr, h, zero_comp])

end CatLib.ModularFunctor
