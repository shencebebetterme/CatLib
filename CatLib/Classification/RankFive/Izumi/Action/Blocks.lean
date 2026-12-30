/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:15:15 +08:00
-/
module

public import CatLib.Models.IzumiXu.Category
public import CatLib.FusionCategory.FusionMultiplicity.VertexScale

/-! # Copy matrices on the six exceptional channels

The multiplicity space is indexed by a residue modulo three and a copy
index. A change of the copy basis acts identically in all three residues.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The two copies of each character are three slots apart. -/
def slot (r : Fin 3) (a : Fin 2) : Fin 6 := finProdFinEquiv (a,r)

def residue (i : Fin 6) : Fin 3 := ⟨i.val % 3, by omega⟩
def copy (i : Fin 6) : Fin 2 := ⟨i.val / 3, by omega⟩

theorem slot_val : ∀ r a, (slot r a).val = r.val + 3*a.val := by decide
@[simp] theorem residue_slot : ∀ r a, residue (slot r a) = r := by decide
@[simp] theorem copy_slot : ∀ r a, copy (slot r a) = a := by decide
@[simp] theorem slot_surj : ∀ i, slot (residue i) (copy i) = i := by decide

theorem sum_slots (f : Fin 6 → ℂ) : ∑ i, f i = ∑ r : Fin 3, ∑ a : Fin 2, f (slot r a) := by
  exact ((@finProdFinEquiv 2 3).sum_comp f).symm.trans
    ((Fintype.sum_prod_type _).trans Finset.sum_comm)

def block (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => if residue i = residue j then U (copy i) (copy j) else 0

variable (U V : Matrix (Fin 2) (Fin 2) ℂ)

@[simp] theorem block_slot (r s : Fin 3) (a b : Fin 2) :
    block U (slot r a) (slot s b) = if r = s then U a b else 0 := by
  simp [block]

theorem block_row (f : Fin 6 → ℂ) (i : Fin 6) :
    ∑ j, block U i j * f j = ∑ a : Fin 2, U (copy i) a * f (slot (residue i) a) := by
  rw [sum_slots,Finset.sum_eq_single (residue i)]
  · simp [block]
  · intro r _ h
    simp [block,Ne.symm h]
  · simp

theorem block_col (f : Fin 6 → ℂ) (i : Fin 6) :
    ∑ j, f j * block U j i = ∑ a : Fin 2, f (slot (residue i) a) * U a (copy i) := by
  rw [sum_slots,Finset.sum_eq_single (residue i)]
  · simp [block]
  · intro r _ h
    simp [block,h]
  · simp

@[simp] theorem block_one : block 1 = 1 := by
  ext i j
  obtain ⟨r,a,rfl⟩ : ∃ r a, i = slot r a := ⟨_,_,(slot_surj _).symm⟩
  obtain ⟨s,b,rfl⟩ : ∃ s b, j = slot s b := ⟨_,_,(slot_surj _).symm⟩
  have h : slot r a = slot s b ↔ r = s ∧ a = b := by
    simp [slot,finProdFinEquiv.injective.eq_iff,and_comm]
  simp [Matrix.one_apply,h,ite_and]

theorem block_mul : block U * block V = block (U * V) := by
  ext i j
  rw [Matrix.mul_apply,block_row]
  by_cases h : residue i = residue j
  · simp [block,h,Matrix.mul_apply]
  · simp [block,h]

@[simp] theorem block_transpose : (block U)ᵀ = block Uᵀ := by
  ext i j
  simp [block,eq_comm]

theorem block_orthogonal (h : U * Uᵀ = 1) : block U * (block U)ᵀ = 1 := by
  rw [block_transpose,block_mul,h,block_one]

end CatLib.IzumiXu.Action
