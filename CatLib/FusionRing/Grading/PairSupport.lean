/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:51:06 +08:00
-/
module

public import CatLib.FusionRing.Grading.AdjointComponents

/-! # Rectangles in fusion subcategories of tensor products

Nikshych, Theorem 2.2. The nonempty rows of the support form a group.
The proof works for unital based rings without a finite-rank hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {ι κ A B : Type*} [Ring A] [Ring B] {R : BasedRingData ι A} {S : BasedRingData κ B}

/-- The closure conditions on pairs of simple labels. -/
structure PairSupport (R : BasedRingData ι A) (S : BasedRingData κ B) where
  rel : ι → κ → Prop
  unit : ∃ i j, R.basis i = 1 ∧ S.basis j = 1 ∧ rel i j
  dual : ∀ {i j}, rel i j → rel (R.dual i) (S.dual j)
  mul : ∀ {i j i' j' x y}, rel i j → rel i' j' → R.Occurs i i' x → S.Occurs j j' y → rel x y

namespace PairSupport
variable (P : PairSupport R S)

def left : Set ι := {i | ∃ j, P.rel i j}
def right : Set κ := {j | ∃ i, P.rel i j}

include P in
theorem leftUnit : R.IsUnital := by
  obtain ⟨i,_,e,_⟩ := P.unit
  exact ⟨i,e⟩

include P in
theorem rightUnit : S.IsUnital := by
  obtain ⟨_,j,_,e,_⟩ := P.unit
  exact ⟨j,e⟩

theorem left_mul {i j x : ι} (a : i ∈ P.left) (b : j ∈ P.left) (h : R.Occurs i j x) :
    x ∈ P.left := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨w,hw⟩ := S.exists_product_index P.rightUnit u v
  exact ⟨w,P.mul hu hv h hw⟩

theorem right_mul {i j x : κ} (a : i ∈ P.right) (b : j ∈ P.right) (h : S.Occurs i j x) :
    x ∈ P.right := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨w,hw⟩ := R.exists_product_index P.leftUnit u v
  exact ⟨w,P.mul hu hv hw h⟩

/-- Three corners of a rectangle force the fourth by Frobenius reciprocity. -/
theorem rectangle {i i' : ι} {j j' : κ} (a : P.rel i j) (b : P.rel i' j) (c : P.rel i' j') :
    P.rel i j' := by
  obtain ⟨t,h⟩ := R.exists_product_index P.leftUnit i (R.dual i')
  obtain ⟨_,u,_,e,_⟩ := P.unit
  have p := P.mul a (P.dual b) h ((S.coeff_dual_unit e j).trans_ne one_ne_zero)
  have q := (R.occurs_right_dual _ _ _).mp h
  rw [R.dual_involutive] at q
  exact P.mul p c q ((S.occurs_unit_left e _ _).mpr rfl)

theorem row_eq {i i' : ι} {j : κ} (a : P.rel i j) (b : P.rel i' j) : P.rel i = P.rel i' :=
  funext fun _ => propext ⟨P.rectangle b a,P.rectangle a b⟩

/-- The nonempty rows. Equal rows are represented by the same element. -/
@[ext] structure Block where
  row : κ → Prop
  realized : ∃ i ∈ P.left, P.rel i = row

def degree (i : P.left) : P.Block := ⟨P.rel i.val,i.val,i.property,rfl⟩

theorem degree_surj : Function.Surjective P.degree := by
  intro g
  obtain ⟨i,h,e⟩ := g.realized
  exact ⟨⟨i,h⟩,Block.ext e⟩

def repr (g : P.Block) : P.left := (P.degree_surj g).choose

@[simp] theorem degree_repr (g : P.Block) : P.degree (P.repr g) = g := (P.degree_surj g).choose_spec

def degree' (j : P.right) : P.Block :=
  P.degree ⟨j.property.choose,j.val,j.property.choose_spec⟩

theorem matched (i : P.left) (j : P.right) : P.rel i.val j.val ↔ P.degree i = P.degree' j := by
  constructor
  · exact fun h => Block.ext (P.row_eq h j.property.choose_spec)
  intro e
  change (P.degree i).row j.val
  rw [e]
  exact j.property.choose_spec

theorem degree'_surj : Function.Surjective P.degree' := by
  intro g
  obtain ⟨i,rfl⟩ := P.degree_surj g
  obtain ⟨j,h⟩ := i.property
  exact ⟨⟨j,i.val,h⟩,((P.matched i _).mp h).symm⟩

instance [Finite ι] : Finite P.Block := Finite.of_surjective _ P.degree_surj

end PairSupport
end CatLib
