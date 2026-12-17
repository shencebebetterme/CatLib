/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:03:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraCoordinates

/-! # Left traces in prefix-dual notation

In EGNO a map from the iterated prefix dual of X to X has a left trace.
The two consecutive left dual pairings identify X with the postfix double
dual of the domain. Reversing the tensor product turns this left trace
into the trace of the mate.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter MonoidalOpposite
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual
attribute [local instance] FusionCategory.reverseTensor
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Identify X with the chosen postfix double dual of its prefix double dual. -/
def prefixComparison (X : C) : X ≅ (doubleDual C).obj (ᘁ(ᘁX) : C) :=
  rightDualIso (LeftRigidCategory.leftDual X).exact (HasRightDual.exact (X := (ᘁX : C))) ≪≫
    dualIso (rightDualIso (HasRightDual.exact (X := (ᘁ(ᘁX) : C))) (LeftRigidCategory.leftDual (ᘁX : C)).exact)

/-- EGNO's left trace of a map from the prefix double dual to the object. -/
def prefixTrace {X : C} (a : (ᘁ(ᘁX) : C) ⟶ X) : k :=
  quantumDimension k (a ≫ (prefixComparison k X).hom)

/-- The prefix-coordinate trace is evaluated by closing the two given pairings. -/
theorem prefixTrace_eval {X : C} (a : (ᘁ(ᘁX) : C) ⟶ X) :
    (η_ (ᘁ(ᘁX) : C) (ᘁX : C)) ≫ a ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = prefixTrace k a • 𝟙 (𝟙_ C) := by
  rw [prefixTrace, ← quantumDimension_asHom]
  exact (leftQuantumTrace_of_pairings (LeftRigidCategory.leftDual (ᘁX : C)).exact
    (LeftRigidCategory.leftDual X).exact a).symm

/-- A single left dual in the original category is a right dual in the tensor opposite.
Its mate has precisely the left trace in the original category. -/
theorem prefixTrace_eq_mate {X : C} (f : (doubleDual Cᴹᵒᵖ).obj (mop X) ⟶ mop X) :
    prefixTrace k f.unmop = quantumDimension k (rightAdjointMate f) := by
  let := FusionCategory.simpleUnit (C := Cᴹᵒᵖ) k
  apply smul_left_injective k (id_nonzero (𝟙_ Cᴹᵒᵖ))
  have h := congrArg Quiver.Hom.mop (prefixTrace_eval k f.unmop)
  change _ = prefixTrace k f.unmop • 𝟙 (𝟙_ Cᴹᵒᵖ) at h
  refine h.symm.trans (Eq.trans ?_ (quantumDimension_asHom k (rightAdjointMate f)))
  change _ = η_ ((mop X)ᘁ : Cᴹᵒᵖ) (((mop X)ᘁ)ᘁ : Cᴹᵒᵖ) ≫ (rightAdjointMate f) ▷ _ ≫ _
  exact (congrArg ((η_ ((mop X)ᘁ : Cᴹᵒᵖ) (((mop X)ᘁ)ᘁ : Cᴹᵒᵖ)) ≫ ·)
    (rightAdjointMate_comp_evaluation f)).symm

/-- The reverse of `oppositeLift` moves the second factor's coordinates to the first. -/
def liftBack {X : C} (p : Pairings X)
    (a : mop p.dual ⟶ (doubleDual Cᴹᵒᵖ).obj (mop p.dual)) : X ⟶ (doubleDual C).obj X :=
  @rightAdjointMateEquiv C _ _ p.dual p.dual p.left p.left
    ((a ≫ (oppositePairings k p).liftIso.inv).unmop) ≫ p.liftIso.hom

@[simp] theorem oppositeLift_liftBack {X : C} (p : Pairings X)
    (a : mop p.dual ⟶ (doubleDual Cᴹᵒᵖ).obj (mop p.dual)) :
    oppositeLift k p (liftBack k p a) = a := by
  unfold oppositeLift liftBack
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]
  change (a ≫ (oppositePairings k p).liftIso.inv) ≫ (oppositePairings k p).liftIso.hom = a
  simp

theorem liftBack_trace [IsAlgClosed k] {X : C} [Simple X] (p : Pairings X)
    (a : mop p.dual ⟶ (doubleDual Cᴹᵒᵖ).obj (mop p.dual)) :
    quantumDimension k (liftBack k p a) = quantumDimension k a := by
  rw [← oppositeLift_trace k p (liftBack k p a), oppositeLift_liftBack]

end CatLib.CanonicalAlgebra
