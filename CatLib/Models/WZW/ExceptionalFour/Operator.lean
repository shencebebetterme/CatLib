/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:17:45 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.AnnulusModel

/-! # An involutive braided operator for the level-four G₂ extension

Two copies of the weight ρ carry the prescribed two-dimensional
matrices on every vector channel. Their anticommutation in path
coordinates lifts to a categorical relation on the tensor square.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000

open MonoidalLinear MonoidalPreadditive BraidedCategory
open Category Preadditive

namespace Gates

abbrev U := Fin 2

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
  have t := inc_out 0 0
  rw [ite_eq_left rfl, ← comp_id (inc 0), h, comp_zero, zero_comp] at t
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

variable (spin : Path → Matrix U U ℂ)

def gate (r s : U) := ∑ i, spin i r s • P i

def op : V ⊗ N ⟶ V ⊗ N :=
  ∑ r, ∑ s, V ◁ out r ≫ gate spin r s ≫ V ◁ inc s

theorem op_cell (r s : U) : cell L r s (op spin) = gate spin r s := by
  change V ◁ inc r ≫ (op spin) ≫ V ◁ out s = _
  simp only [op, sum_comp, comp_sum, assoc, ← whiskerLeft_comp, inc_out]
  simp_rw [← assoc (V ◁ inc r), ← whiskerLeft_comp, inc_out]
  simp [ite_comp, comp_ite, apply_ite (V ◁ ·)]

@[reassoc] theorem gate_in (i : Path) (r s : U) : P i ≫ gate spin r s = spin i r s • P i := by
  simp [gate, comp_sum, Linear.comp_smul, P_mul, smul_ite]

@[reassoc] theorem gate_out (i : Path) (r s : U) : gate spin r s ≫ P i = spin i r s • P i := by
  simp [gate, sum_comp, Linear.smul_comp, P_mul, smul_ite]

theorem op_sq (spin_sq : ∀ i, spin i * spin i = 1) : (op spin) ≫ (op spin) = 𝟙 _ := by
  apply cells L
  intro r s
  change cell L r s ((op spin) ≫ (op spin)) = cell L r s (𝟙 (L.obj N))
  rw [cell_comp, cell_id L r s]
  change _ = if r = s then 𝟙 (V ⊗ Y) else 0
  simp only [op_cell]
  have h (i : Path) : P i ≫ (∑ t, gate spin r t ≫ gate spin t s) = P i ≫ (if r = s then 𝟙 _ else 0) := by
    simp only [comp_sum, gate_in_assoc, Linear.smul_comp, gate_in, smul_smul,
      ← Finset.sum_smul, ← Matrix.mul_apply, spin_sq, Matrix.one_apply]
    split <;> simp
  have eq : 𝟙 (L.obj Y) = ∑ i, P i := P_sum.symm
  conv => lhs; rw [← id_comp (∑ t, _), eq, sum_comp]
  simp_rw [h]
  rw [← sum_comp,P_sum,id_comp]

def acting := V ◁ (op spin)
def turned := BraidedOperator.first (op spin) V

theorem acting_cell (r s : U) : cell LL r s (acting spin) = V ◁ gate spin r s := by
  change V ◁ V ◁ inc r ≫ V ◁ (op spin) ≫ V ◁ V ◁ out s = _
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← op_cell]
  rfl

theorem turned_cell (r s : U) : cell LL r s (turned spin) =
    ∑ k, spin k r s • (C.hom ≫ p k ≫ C.inv) := by
  let D := BraidedOperator.cross V V N
  have t : D.inv ≫ V ◁ V ◁ out s = V ◁ V ◁ out s ≫ C.inv := by
    apply (cancel_epi D.hom).mp
    rw [Iso.hom_inv_id_assoc, ← assoc, ← BraidedOperator.cross_last, assoc, Iso.hom_inv_id, comp_id]
  change V ◁ V ◁ inc r ≫ (D.hom ≫ (acting spin) ≫ D.inv) ≫ V ◁ V ◁ out s = _
  rw [assoc,assoc,t,BraidedOperator.cross_last_assoc,← assoc (acting spin),← assoc (V ◁ V ◁ inc r)]
  change C.hom ≫ cell LL r s (acting spin) ≫ C.inv = _
  rw [acting_cell]
  simp only [gate, whiskerLeft_sum, whiskerLeft_smul, sum_comp, comp_sum, Linear.smul_comp,
    Linear.comp_smul, p]

@[reassoc] theorem acting_in (i : Path) (r s : U) :
    p i ≫ cell LL r s (acting spin) = spin i r s • p i := by
  rw [acting_cell,p,← whiskerLeft_comp,gate_in,whiskerLeft_smul]

@[reassoc] theorem acting_out (i : Path) (r s : U) :
    cell LL r s (acting spin) ≫ p i = spin i r s • p i := by
  rw [acting_cell,p,← whiskerLeft_comp,gate_out,whiskerLeft_smul]

theorem left_term (i j : Path) (r s : U) :
    p i ≫ cell LL r s ((acting spin) ≫ (turned spin)) ≫ p j =
      ∑ k, (spin i * spin k) r s • (p i ≫ C.hom ≫ p k ≫ C.inv ≫ p j) := by
  rw [cell_comp]
  simp only [sum_comp, comp_sum, acting_in_assoc, Linear.smul_comp, turned_cell,
    Linear.comp_smul, assoc, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Matrix.mul_apply, mul_comm]

theorem right_term (i j : Path) (r s : U) :
    p i ≫ cell LL r s ((turned spin) ≫ (acting spin)) ≫ p j =
      ∑ k, (spin k * spin j) r s • (p i ≫ C.hom ≫ p k ≫ C.inv ≫ p j) := by
  rw [cell_comp]
  simp only [sum_comp, comp_sum, assoc, acting_out, turned_cell,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Matrix.mul_apply]

private theorem projected (a : Target) (v : X (target a) ⟶ W) (i j k : Path) :
    v ≫ p i ≫ C.hom ≫ p k ≫ C.inv ≫ p j =
      (mat a C.hom i k * mat a C.inv k j) • (v ≫ π a i ≫ ι a j) := by
  rw [← assoc v (p i),path_expand,assoc,assoc,← assoc C.hom (p k),
    ← assoc (ι a i),path_action,Linear.smul_comp,path_action,smul_smul,
    Linear.comp_smul,Linear.comp_smul]

variable (hspin : ∀ (A : Annulus) a i j r s,
  ∑ k, ((spin i * spin k) r s + (spin k * spin j) r s) * (A.C a i k * A.Ci a k j) = 0)

include hspin in
private theorem relation (i j : Path) (r s : U) :
    p i ≫ cell LL r s (acting spin ≫ turned spin) ≫ p j +
      p i ≫ cell LL r s (turned spin ≫ acting spin) ≫ p j = 0 := by
  rw [left_term,right_term,← Finset.sum_add_distrib]
  apply simple_ext
  intro a v
  obtain ⟨a,rfl⟩ := target_bijective.surjective a
  have zero : ∑ k, ((spin i * spin k) r s + (spin k * spin j) r s) *
      (mat a C.hom i k * mat a C.inv k j) = 0 := hspin crossingData a i j r s
  simp only [comp_sum,← add_smul,Linear.comp_smul,projected,smul_smul,
    ← Finset.sum_smul,zero,zero_smul,comp_zero]

include hspin in
theorem anti : BraidedOperator.Rel (op spin) (op spin) (-1) := by
  change (acting spin) ≫ (turned spin) = (-1 : ℂ) • ((turned spin) ≫ (acting spin))
  rw [neg_one_smul, ← add_eq_zero_iff_eq_neg]
  apply cells LL
  intro r s
  change cell LL r s ((acting spin) ≫ (turned spin) + (turned spin) ≫ (acting spin)) = cell LL r s 0
  have expand (m : W ⟶ W) : m = ∑ i, ∑ j, p i ≫ m ≫ p j := by
    simp only [← comp_sum, sum_p, comp_id, ← sum_comp, id_comp]
  have e : cell LL r s ((acting spin) ≫ (turned spin)) + cell LL r s ((turned spin) ≫ (acting spin)) = 0 := by
    rw [expand (cell LL r s ((acting spin) ≫ (turned spin))), expand (cell LL r s ((turned spin) ≫ (acting spin))),
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ relation spin hspin i j r s
  simpa only [cell, add_comp, comp_add, zero_comp, comp_zero] using e

end Gates

/-- The nonconstant vector channel survives a connected étale quotient. -/
theorem spin_quotient
    (h : ∃ spin : Path → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, spin i * spin i = 1) ∧ ∀ (A : Annulus) a i j r s,
        ∑ k, ((spin i * spin k) r s + (spin k * spin j) r s) *
          (A.C a i k * A.Ci a k j) = 0) :
    ∃ (Q : S) (_ : MonObj Q), IsConnectedEtaleAlgebraObject ℂ Q ∧
      1 < Module.finrank ℂ (V ⟶ (V ⊗ V) ⊗ Q) := by
  obtain ⟨spin,sq,rel⟩ := h
  exact BraidedOperator.etale_of_clifford Gates.N Gates.N_ne (Gates.op spin)
    (Gates.op_sq spin sq) (Gates.anti spin rel) middle.i (inc_ne middle) e1 eig gap

end CatLib.WZW.ExceptionalFour
