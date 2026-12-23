/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:13:02 +08:00
-/
module

public import CatLib.FusionCategory.Morita.LeftEndAction
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! # Simplicity under duality of one-sided modules -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing.LeftEnd
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M : C} [ModObj A M]
local notation "R" => dualOfLeft A M
local notation "J" => (Mᘁ : C)
local notation "D" => ((Mᘁ : C)ᘁ : C)
local notation "μM" => ModObj.smul (M := A) (X := M)
variable {H : C} (a : ModuleInternalHom C (dualOfLeft A M) (dualOfLeft A M) H)
set_option quotPrecheck false
local notation "T" => relativeTensor (R).action (N := M)
local notation "πM" => relativeTensor.π (R).action (N := M)
local notation "L" => LeftActionModules.ofAction (A := A) M

omit [IsAlgClosed k] in
theorem linear_iff (f : M ⟶ M) :
    (A ◁ f ≫ μM = μM ≫ f) ↔
      fᘁ ▷ A ≫ rightDualAction A M = rightDualAction A M ≫ fᘁ := by
  let : HasLeftDual (J) := { leftDual := M, exact := inferInstanceAs (ExactPairing M (J)) }
  have l (g h : A ⊗ M ⟶ M) : g = h ↔ (J) ◁ g ≫ ε_ M J = (J) ◁ h ≫ ε_ M J := by
    rw [← cancel_mono (ρ_ M).inv]
    erw [← tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := J),
      ← tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := J),Equiv.apply_eq_iff_eq]
    rfl
  have r (g h : (J) ⊗ A ⟶ (J)) : g = h ↔ g ▷ M ≫ ε_ M J = h ▷ M ≫ ε_ M J := by
    rw [← cancel_mono (λ_ (J)).inv,← tensorRightHomEquiv_whiskerRight_comp_evaluation,
      ← tensorRightHomEquiv_whiskerRight_comp_evaluation,Equiv.apply_eq_iff_eq]
  rw [l,r,comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    rightDualAction_eval,associator_naturality_left_assoc,← whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualAction_eval,associator_naturality_right_assoc,
    cancel_epi]
  simp only [whiskerLeft_comp,Category.assoc,eq_comm]

def dualEnd : ((L) ⟶ (L)) ≃ₗ[k] ((R) ⟶ (R)) := by
  let e := rightAdjointMateEquiv M M
  let w (f : M ⟶ M) : (A ◁ f ≫ μM = μM ≫ f) ↔
      e f ▷ A ≫ rightDualAction A M = rightDualAction A M ≫ e f := by
    simpa only [e,rightAdjointMateEquiv_apply] using linear_iff k (A := A) f
  refine {
    toFun := fun g => ⟨e g.f,(w g.f).mp g.h⟩
    invFun := fun g => ⟨e.symm g.f,?_⟩
    left_inv := fun g => Monad.Algebra.Hom.ext (e.symm_apply_apply g.f)
    right_inv := fun g => Monad.Algebra.Hom.ext (e.apply_symm_apply g.f)
    map_add' := ?_
    map_smul' := ?_ }
  · intro f g
    apply Monad.Algebra.Hom.ext
    change e (f.f + g.f) = e f.f + e g.f
    simp [e,rightAdjointMate]
  · intro r f
    apply Monad.Algebra.Hom.ext
    change e (r • f.f) = r • e f.f
    simp [e,rightAdjointMate]
  · change A ◁ e.symm g.f ≫ μM = μM ≫ e.symm g.f
    rw [w,e.apply_symm_apply]
    exact g.h

include h in
theorem simple_iff : Simple (L) ↔ Simple (R) := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A
  let ss := IsMultifusionCategory.semisimple (C := C) (k := k)
  let := LeftActionModules.finiteAbelian (M := C) k A (separable h) ss
  have w := (dualEnd k (A := A) (M := M)).finrank_eq
  constructor
  · intro s
    apply (RightModules.semisimple_of_fusion k (separable h) (R)).simple_of_end_finrank_one k
    rw [← w,finrank_endomorphism_simple_eq_one]
  · intro s
    apply (LeftActionModules.semisimple C A k (separable h) ss (L)).simple_of_end_finrank_one k
    rw [w,finrank_endomorphism_simple_eq_one]

end CatLib.FrobeniusPairing.LeftEnd
