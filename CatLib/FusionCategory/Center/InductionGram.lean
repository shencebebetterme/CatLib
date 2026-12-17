/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:30:56 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedUnit
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Restriction Gram entries from the two tensor actions -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
section
variable (k : Type*) [Field k] [IsAlgClosed k]
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
  [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))]

/-- The inner product of two columns of the center restriction matrix counts
intertwiners between left and right multiplication on the simple objects. -/
theorem restriction_gram_tensor (i j : SimpleClass C) :
    ∑ b : SimpleClass (Center C), restrictionCoeff k (Center.forget C) i b *
      restrictionCoeff k (Center.forget C) j b =
    ∑ l : SimpleClass C, Module.finrank k (i.rep ⊗ l.rep ⟶ l.rep ⊗ j.rep) := by
  rw [adjoint_gram k (inductionAdjunction (C := C) k).2]
  let W (l : SimpleClass C) := (l.rep ⊗ j.rep) ⊗ (l.repᘁ : C)
  let f : (i.rep ⟶ ⨁ W) ≃ₗ[k] ((l : SimpleClass C) → i.rep ⟶ W l) := {
    toFun := fun m l => m ≫ biproduct.π W l
    invFun := biproduct.lift
    left_inv := by intro m; ext; simp
    right_inv := by intro m; funext; simp
    map_add' := by intro a b; funext; simp
    map_smul' := by intro r a; funext; simp }
  change Module.finrank k (i.rep ⟶ ⨁ W) = _
  rw [f.finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun l _ =>
    (tensorRightHomLinearEquiv k i.rep l.rep (l.repᘁ) (l.rep ⊗ j.rep)).symm.finrank_eq

end

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The intertwiner formula for the complex central restriction matrix. -/
theorem induction_gram_tensor (i j : SimpleClass C) :
    ∑ b : SimpleClass (Center C), restrictionCoeff ℂ (Center.forget C) i b *
      restrictionCoeff ℂ (Center.forget C) j b =
    ∑ l : SimpleClass C, Module.finrank ℂ (i.rep ⊗ l.rep ⟶ l.rep ⊗ j.rep) :=
  restriction_gram_tensor ℂ i j

/-- Induction of an invertible simple has squared multiplicity norm at most
the rank. Commutativity of the fusion ring is unnecessary for this bound. -/
theorem induction_gram_le_rank (i : SimpleClass C) (inv : IsTensorInvertible i.rep) :
    (∑ b : SimpleClass (Center C), restrictionCoeff ℂ (Center.forget C) i b ^ 2) ≤
    Fintype.card (SimpleClass C) := by
  simp only [pow_two,induction_gram_tensor]
  let := inv.isEquivalence_tensorLeft
  let := inv.isEquivalence_tensorRight
  calc
    _ ≤ ∑ _ : SimpleClass C, 1 := Finset.sum_le_sum fun l _ => by
      let : Simple (i.rep ⊗ l.rep) := simple_obj (tensorLeft i.rep) l.rep
      let : Simple (l.rep ⊗ i.rep) := simple_obj (tensorRight i.rep) l.rep
      rw [finrank_hom_simple_simple ℂ]
      split <;> omega
    _ = _ := by simp

end CatLib.FusionCenter
