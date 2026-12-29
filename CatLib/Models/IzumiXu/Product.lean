/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:51:24 +08:00
-/
module

public import CatLib.Models.IzumiXu.Phase

/-! # Product of Izumi–Xu and the three-element Tambara–Yamagami category -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Diagonal
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open FusionMultiplicity
abbrev I := Label × TYLabel
abbrev M := Fin 3 × Unit

abbrev jointRules := (rules .three).prod (TambaraYamagami.rules Group)

def joint : jointRules.Recoupling ℂ :=
  (recoupling .three).prod (TambaraYamagami.recoupling chi tau)

def dualPair (i : I) : I := (dual i.1,TambaraYamagami.dual i.2)

theorem dualPair_dualPair : Function.Involutive dualPair :=
  fun i => Prod.ext (involutive i.1) (TambaraYamagami.dual_dual i.2)

theorem vac_unique (i : I) (j : M) :
    jointRules.allows (dualPair i) i jointRules.unit j = decide (j = jointRules.unitSlot) := by
  change ((rules .three).allows (dual i.1) i.1 (rules .three).unit j.1 &&
    (TambaraYamagami.rules Group).allows (TambaraYamagami.dual i.2) i.2 (TambaraYamagami.rules Group).unit j.2) = _
  rw [vacuum_unique,TambaraYamagami.vacuum_unique]
  simp [Prod.ext_iff,jointRules,Rules.prod]

theorem vac_ne (i : I) :
    joint.F i (dualPair i) i i jointRules.vacuum jointRules.vacuum ≠ 0 := by
  apply mul_ne_zero (vacuum_ne .three i.1)
  change (TambaraYamagami.recoupling chi tau).F i.2 (TambaraYamagami.dual i.2) i.2 i.2
    (TambaraYamagami.rules Group).vacuum (TambaraYamagami.rules Group).vacuum ≠ 0
  rw [TambaraYamagami.vacuum_forward]
  split
  · exact TambaraYamagami.IsParameterPair.tau_ne_zero (χ:=chi)
  · exact one_ne_zero

theorem vac_eq (i : I) :
    joint.G (dualPair i) i (dualPair i) (dualPair i) jointRules.vacuum jointRules.vacuum =
      joint.F i (dualPair i) i i jointRules.vacuum jointRules.vacuum :=
  congrArg₂ (· * ·) (vacuum_eq .three i.1) (TambaraYamagami.vacuum_inverse chi tau i.2)

abbrev Space := joint.Space

instance : RigidCategory Space :=
  joint.rigidOfDualLabels dualPair dualPair_dualPair fun i =>
    joint.exactPairingOfVacuum i (dualPair i) (vac_unique i) (vac_ne i) (vac_eq i)

instance fusionStructure : FusionCategory ℂ Space := FusionCategory.ofExisting ℂ Space

theorem count (a b c : I) : Fintype.card {s // jointRules.allows a b c s} =
    multiplicity a.1 b.1 c.1 * TambaraYamagami.fusion a.2 b.2 c.2 := by
  let e : {s // jointRules.allows a b c s} ≃
      {i // (rules .three).allows a.1 b.1 c.1 i} × {j // (TambaraYamagami.rules Group).allows a.2 b.2 c.2 j} :=
    { toFun := fun s => (⟨s.val.1,(Bool.and_eq_true_iff.mp s.property).1⟩,
        ⟨s.val.2,(Bool.and_eq_true_iff.mp s.property).2⟩)
      invFun := fun p => ⟨(p.1.val,p.2.val),Bool.and_eq_true_iff.mpr ⟨p.1.property,p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,TambaraYamagami.slots_card,(channels .three).slots_card]
  rfl

def dim (i : I) := dimension .three i.1 * TambaraYamagami.dimension Group i.2

theorem joint_character {n : ℕ} (e : Fin n ≃ I) :
    (categoryTable ℂ (joint.numbering e)).DimensionCharacter (fun i => dim (e i)) := by
  constructor
  · intro i
    apply mul_pos ((character .three).positive _)
    cases (e i).2 with
    | grp => simp
    | duality => exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · intro i j
    have hi := (character .three).map_mul (e i).1 (e j).1
    simp_rw [table] at hi
    have ht (x y : TYLabel) :
        TambaraYamagami.dimension Group x * TambaraYamagami.dimension Group y =
        ∑ z, (TambaraYamagami.fusion x y z:ℝ) * TambaraYamagami.dimension Group z := by
      cases x <;> cases y <;> simp [TambaraYamagami.sum_label,Nat.cast_ite,← sq]
    simp_rw [joint.categoryTable_numbering,count,Nat.cast_mul]
    let f (x : I) := ((multiplicity (e i).1 (e j).1 x.1 : ℝ) *
      (TambaraYamagami.fusion (e i).2 (e j).2 x.2:ℝ)) * dim x
    change _ = ∑ l, f (e l)
    rw [e.sum_comp,Fintype.sum_prod_type]
    unfold dim
    rw [mul_mul_mul_comm,hi,ht,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by dsimp [f,dim];ring

abbrev line (i : I) : Space := GradedVec.line ℂ i

theorem line_dim (i : I) : fusionFPDim ℂ (line i) = dim i := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨a,rfl⟩ := e.surjective i
  let := GradedVec.simple_line ℂ (e a)
  exact (fusionFPDim_iso ℂ (SimpleClass.repOfIso (line (e a)))).symm.trans
    ((categoryTable_fpDim ℂ (joint.numbering e) a).symm.trans ((joint_character e).fpDim_eq a))

end CatLib.IzumiXu.Diagonal
