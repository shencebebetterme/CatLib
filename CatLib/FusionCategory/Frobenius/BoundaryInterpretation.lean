/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:09:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairedBoundary
public import CatLib.FusionCategory.Frobenius.DirectedClosure

/-! # Interpreting each oriented boundary at an open cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

open Contraction
variable (d : ∀ X : C, HasLeftDual X)

def interpret : ∀ A : Shape C, Orient A → Boundary r A.eval
  | .one, _ => ⟨Operator.unit r,.unit⟩
  | .strand X, x => cond x (Boundary.neg r (d X)) (Boundary.pos r X)
  | .prod A B, x =>
      ⟨(interpret A x.1).val.pair (interpret B x.2).val,
        .pair (interpret A x.1).property (interpret B x.2).property⟩
  | .dual A, x => (interpret A ((signs A).flip x)).dual

variable {A B : Shape C} {x : Orient A} {y : Orient B}

abbrev Valid (A B : Shape C) (f : A.eval ⟶ B.eval) (x : Orient A) (y : Orient B) :=
  Operator.Good (interpret r d A x).val (interpret r d B y).val f

theorem valid_move {e : A.eval ≅ B.eval} (h : SignedMove A B e x y) :
    Valid r d A B e.hom x y ∧ Valid r d B A e.inv y x := by
  induction h with
  | refl A x => exact ⟨Operator.identity _,Operator.identity _⟩
  | symm _ a => exact ⟨a.2,a.1⟩
  | trans _ _ a b => exact ⟨a.1.comp b.1,b.2.comp a.2⟩
  | tensor _ _ a b => exact ⟨a.1.tensor b.1,a.2.tensor b.2⟩
  | assoc A B D x y z =>
    exact Operator.assoc (interpret r d A x).val (interpret r d B y).val (interpret r d D z).val
  | left A x => exact Operator.left (interpret r d A x).val
  | right A x => exact Operator.right (interpret r d A x).val
  | braid A B x y =>
    exact ((interpret r d A x).property.both (interpret r d B y).property).1

theorem valid_pair (A : Shape C) (x : Orient A) :
    Operator.Pair (interpret r d A x).val (interpret r d A.dual ((signs A).flip x)).val
      (RightRigidCategory.rightDual A.eval).exact := by
  change Operator.Pair _ (interpret r d A ((signs A).flip ((signs A).flip x))).dual.val _
  rw [(signs A).invol x]
  exact Boundary.paired _

theorem valid_partner (A : Shape C) (x : Orient A) :
    Operator.Pair (interpret r d A ((signs A).flip x)).val (interpret r d A.dual x).val
      (RightRigidCategory.rightDual A.eval).exact :=
  Boundary.paired _

end CatLib.Frobenius.Alexander
