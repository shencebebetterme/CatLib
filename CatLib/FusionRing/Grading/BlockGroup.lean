/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:51:56 +08:00
-/
module

public import CatLib.FusionRing.Grading.PairSupport

/-! # The common grading group of a closed support of pairs -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {ι κ A B : Type*} [Ring A] [Ring B] {R : BasedRingData ι A} {S : BasedRingData κ B}
namespace PairSupport
variable (P : PairSupport R S)

def unitIndex : P.left := ⟨P.unit.choose,P.unit.choose_spec.choose,
  P.unit.choose_spec.choose_spec.2.2⟩

theorem unitIndex_spec : R.basis P.unitIndex.val = 1 := P.unit.choose_spec.choose_spec.1

def dualIndex (i : P.left) : P.left :=
  ⟨R.dual i.val,S.dual i.property.choose,P.dual i.property.choose_spec⟩

def product (i j : P.left) : P.left :=
  ⟨R.productIndex P.leftUnit i.val j.val,P.left_mul i.property j.property
    (R.productIndex_spec P.leftUnit _ _)⟩

theorem product_spec (i j : P.left) : R.Occurs i.val j.val (P.product i j).val :=
  R.productIndex_spec P.leftUnit _ _

instance : One P.Block := ⟨P.degree P.unitIndex⟩
instance : Inv P.Block := ⟨fun g => P.degree (P.dualIndex (P.repr g))⟩
instance : Mul P.Block := ⟨fun g h => P.degree (P.product (P.repr g) (P.repr h))⟩

/-- The product row is independent of labels and of the product constituent. -/
theorem degree_mul {i j x : P.left} (h : R.Occurs i.val j.val x.val) :
    P.degree x = P.degree i * P.degree j := by
  obtain ⟨a,ha⟩ := i.property
  obtain ⟨b,hb⟩ := j.property
  have r (l : P.left) {c : κ} (hl : P.rel l.val c) : P.rel (P.repr (P.degree l)).val c := by
    change (P.degree (P.repr (P.degree l))).row c
    rw [P.degree_repr]
    exact hl
  obtain ⟨y,hy⟩ := S.exists_product_index P.rightUnit a b
  exact Block.ext (P.row_eq (P.mul ha hb h hy)
    (P.mul (r i ha) (r j hb) (P.product_spec _ _) hy))

theorem degree'_mul {i j x : P.right} (h : S.Occurs i.val j.val x.val) :
    P.degree' x = P.degree' i * P.degree' j := by
  obtain ⟨a,ha⟩ := P.degree_surj (P.degree' i)
  obtain ⟨b,hb⟩ := P.degree_surj (P.degree' j)
  have t := P.mul ((P.matched a i).mpr ha) ((P.matched b j).mpr hb) (P.product_spec a b) h
  rw [← (P.matched _ x).mp t,P.degree_mul (P.product_spec a b),ha,hb]

theorem degree_product (i j : P.left) :
    P.degree (P.product i j) = P.degree i * P.degree j :=
  P.degree_mul (P.product_spec i j)

instance blockGroup : Group P.Block where
  mul_assoc a b c := by
    obtain ⟨i,rfl⟩ := P.degree_surj a
    obtain ⟨j,rfl⟩ := P.degree_surj b
    obtain ⟨l,rfl⟩ := P.degree_surj c
    let x := P.product (P.product i j) l
    obtain ⟨t,ht,hx⟩ := (R.occurs_assoc i.val j.val l.val x.val).mp
      ⟨_,P.product_spec i j,P.product_spec _ _⟩
    let y : P.left := ⟨t,P.left_mul j.property l.property ht⟩
    rw [← P.degree_product,← P.degree_product,← P.degree_mul (i := j) (j := l) (x := y) ht]
    exact P.degree_mul (i := i) (j := y) (x := x) hx
  one_mul g := by
    obtain ⟨i,rfl⟩ := P.degree_surj g
    exact (P.degree_mul (i := P.unitIndex) (j := i) (x := i)
      ((R.occurs_unit_left P.unitIndex_spec _ _).mpr rfl)).symm
  mul_one g := by
    obtain ⟨i,rfl⟩ := P.degree_surj g
    exact (P.degree_mul (i := i) (j := P.unitIndex) (x := i)
      ((R.occurs_unit_right P.unitIndex_spec _ _).mpr rfl)).symm
  inv_mul_cancel g := by
    change P.degree (P.dualIndex (P.repr g)) * g = P.degree P.unitIndex
    have d := R.coeff_dual_unit P.unitIndex_spec (R.dual (P.repr g).val)
    rw [R.dual_involutive] at d
    exact ((P.degree_mul (i := P.dualIndex (P.repr g)) (j := P.repr g) (x := P.unitIndex)
      (d.trans_ne one_ne_zero)).trans (by rw [P.degree_repr])).symm

end PairSupport
end CatLib
