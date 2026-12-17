/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:29:41 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Relation

/-! # The Clifford quotient in the level-four A₃ model -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour.Spin
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

open MonoidalLinear MonoidalPreadditive BraidedCategory
open Category Preadditive

attribute [local instance] Abelian.hasFiniteBiproducts

def copies (_ : U) := Y
def N : S := ⨁ copies
def inc (r : U) : Y ⟶ N := biproduct.ι copies r
def out (s : U) : N ⟶ Y := biproduct.π copies s

theorem inc_out (r s : U) : inc r ≫ out s = if r = s then 𝟙 Y else 0 := by
  by_cases e : r = s
  · subst s; simp [inc, out, copies]
  · simp [inc, out, e]

theorem total : ∑ r, out r ≫ inc r = 𝟙 N := biproduct.total (f := copies)

theorem N_ne : 𝟙 N ≠ 0 := by
  intro h
  apply id_nonzero Y
  have t := inc_out ∅ ∅
  rw [ite_eq_left rfl, ← comp_id (inc ∅), h, comp_zero, zero_comp] at t
  exact t.symm

section Blocks
variable (F : S ⥤ S) [F.Additive]

def cell (r s : U) (f : F.obj N ⟶ F.obj N) := F.map (inc r) ≫ f ≫ F.map (out s)

theorem mapped_total : ∑ r, F.map (out r) ≫ F.map (inc r) = 𝟙 (F.obj N) := by
  simp only [← F.map_comp, ← F.map_sum, total, F.map_id]

theorem cells {f g : F.obj N ⟶ F.obj N}
    (h : ∀ r s, cell F r s f = cell F r s g) : f = g := by
  have recover (a : F.obj N ⟶ F.obj N) :
      ∑ r, ∑ s, F.map (out r) ≫ cell F r s a ≫ F.map (inc s) = a := by
    simp only [cell, assoc, ← comp_sum, mapped_total, comp_id]
    simp only [← assoc, ← sum_comp, mapped_total, id_comp]
  rw [← recover f, ← recover g]
  simp only [h]

theorem cell_comp (r s : U) (f g : F.obj N ⟶ F.obj N) :
    cell F r s (f ≫ g) = ∑ t, cell F r t f ≫ cell F t s g := by
  simp only [cell, assoc]
  simp_rw [← assoc (F.map (out _)) (F.map (inc _))]
  rw [← comp_sum, ← comp_sum, ← sum_comp, mapped_total, id_comp]

theorem cell_id (r s : U) :
    cell F r s (𝟙 _) = if r = s then 𝟙 _ else 0 := by
  rw [cell,id_comp,← F.map_comp,inc_out]
  split <;> simp

end Blocks

abbrev L := tensorLeft V
abbrev LL := L ⋙ L

def gate (r s : U) := ∑ i, spin i r s • P i

def op : V ⊗ N ⟶ V ⊗ N :=
  ∑ r, ∑ s, V ◁ out r ≫ gate r s ≫ V ◁ inc s

theorem op_cell (r s : U) : cell L r s op = gate r s := by
  change V ◁ inc r ≫ op ≫ V ◁ out s = _
  simp only [op, sum_comp, comp_sum, assoc, ← whiskerLeft_comp, inc_out]
  simp_rw [← assoc (V ◁ inc r), ← whiskerLeft_comp, inc_out]
  simp [ite_comp, comp_ite, apply_ite (V ◁ ·)]

@[reassoc] theorem gate_in (i : I) (r s : U) : P i ≫ gate r s = spin i r s • P i := by
  simp [gate, comp_sum, Linear.comp_smul, P_mul, smul_ite]

@[reassoc] theorem gate_out (i : I) (r s : U) : gate r s ≫ P i = spin i r s • P i := by
  simp [gate, sum_comp, Linear.smul_comp, P_mul, smul_ite]

theorem op_sq : op ≫ op = 𝟙 _ := by
  apply cells L
  intro r s
  change cell L r s (op ≫ op) = cell L r s (𝟙 (L.obj N))
  rw [cell_comp, cell_id L r s]
  change _ = if r = s then 𝟙 (V ⊗ Y) else 0
  simp only [op_cell]
  have h (i : I) : P i ≫ (∑ t, gate r t ≫ gate t s) = P i ≫ (if r = s then 𝟙 _ else 0) := by
    simp only [comp_sum, gate_in_assoc, Linear.smul_comp, gate_in, smul_smul,
      ← Finset.sum_smul, ← Matrix.mul_apply, spin_sq, Matrix.one_apply]
    split <;> simp
  have eq : 𝟙 (L.obj Y) = ∑ i, P i := P_sum.symm
  conv => lhs; rw [← id_comp (∑ t, _), eq, sum_comp]
  simp_rw [h]
  rw [← sum_comp,P_sum,id_comp]

def acting := V ◁ op
def turned := BraidedOperator.first op V

theorem acting_cell (r s : U) : cell LL r s acting = V ◁ gate r s := by
  change V ◁ V ◁ inc r ≫ V ◁ op ≫ V ◁ V ◁ out s = _
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← op_cell]
  rfl

theorem turned_cell (r s : U) : cell LL r s turned =
    ∑ k, spin k r s • (C.hom ≫ p k ≫ C.inv) := by
  let D := BraidedOperator.cross V V N
  have t : D.inv ≫ V ◁ V ◁ out s = V ◁ V ◁ out s ≫ C.inv := by
    apply (cancel_epi D.hom).mp
    rw [Iso.hom_inv_id_assoc, ← assoc, ← BraidedOperator.cross_last, assoc, Iso.hom_inv_id, comp_id]
  change V ◁ V ◁ inc r ≫ (D.hom ≫ acting ≫ D.inv) ≫ V ◁ V ◁ out s = _
  rw [assoc,assoc,t,BraidedOperator.cross_last_assoc,← assoc acting,← assoc (V ◁ V ◁ inc r)]
  change C.hom ≫ cell LL r s acting ≫ C.inv = _
  rw [acting_cell]
  simp only [gate, whiskerLeft_sum, whiskerLeft_smul, sum_comp, comp_sum, Linear.smul_comp,
    Linear.comp_smul, p]

@[reassoc] theorem acting_in (i : I) (r s : U) :
    p i ≫ cell LL r s acting = spin i r s • p i := by
  rw [acting_cell,p,← whiskerLeft_comp,gate_in,whiskerLeft_smul]

@[reassoc] theorem acting_out (i : I) (r s : U) :
    cell LL r s acting ≫ p i = spin i r s • p i := by
  rw [acting_cell,p,← whiskerLeft_comp,gate_out,whiskerLeft_smul]

theorem left_term (i j : I) (r s : U) :
    p i ≫ cell LL r s (acting ≫ turned) ≫ p j =
      ∑ k, (spin i * spin k) r s • (p i ≫ C.hom ≫ p k ≫ C.inv ≫ p j) := by
  rw [cell_comp]
  simp only [sum_comp, comp_sum, acting_in_assoc, Linear.smul_comp, turned_cell,
    Linear.comp_smul, assoc, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Matrix.mul_apply, mul_comm]

theorem right_term (i j : I) (r s : U) :
    p i ≫ cell LL r s (turned ≫ acting) ≫ p j =
      ∑ k, (spin k * spin j) r s • (p i ≫ C.hom ≫ p k ≫ C.inv ≫ p j) := by
  rw [cell_comp]
  simp only [sum_comp, comp_sum, assoc, acting_out, turned_cell,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Matrix.mul_apply]

private theorem relation (i j : I) (r s : U) :
    p i ≫ cell LL r s (acting ≫ turned) ≫ p j +
      p i ≫ cell LL r s (turned ≫ acting) ≫ p j = 0 := by
  rw [left_term, right_term, ← Finset.sum_add_distrib]
  apply simple_ext
  intro a f
  have e : (f ≫ p i) ≫ p i = f ≫ p i := by rw [assoc,p_mul,ite_eq_left rfl]
  simpa only [comp_sum, comp_add, comp_zero, Linear.comp_smul, ← add_smul, factor,
    Matrix.add_apply, step, assoc] using path_relation i j r s _ e

theorem anti : BraidedOperator.Rel op op (-1) := by
  change acting ≫ turned = (-1 : ℂ) • (turned ≫ acting)
  rw [neg_one_smul, ← add_eq_zero_iff_eq_neg]
  apply cells LL
  intro r s
  change cell LL r s (acting ≫ turned + turned ≫ acting) = cell LL r s 0
  have expand (m : W ⟶ W) : m = ∑ i, ∑ j, p i ≫ m ≫ p j := by
    simp only [← comp_sum, sum_p, comp_id, ← sum_comp, id_comp]
  have e : cell LL r s (acting ≫ turned) + cell LL r s (turned ≫ acting) = 0 := by
    rw [expand (cell LL r s (acting ≫ turned)), expand (cell LL r s (turned ≫ acting)),
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ relation i j r s
  simpa only [cell, add_comp, comp_add, zero_comp, comp_zero] using e

/-- A connected étale algebra with a second copy of the exterior channel. -/
theorem spin_quotient : ∃ (Q : S) (_ : MonObj Q), IsConnectedEtaleAlgebraObject ℂ Q ∧
    1 < Module.finrank ℂ (X wedge ⟶ (V ⊗ V) ⊗ Q) :=
  BraidedOperator.etale_of_clifford N N_ne op op_sq anti exterior.i (inc_ne exterior) eigen eig gap

end CatLib.WZW.SpecialLinearFour.Spin
