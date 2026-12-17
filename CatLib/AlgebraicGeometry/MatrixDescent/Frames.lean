/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:16:59 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MatrixDescent.Specialization

/-! # Specializing a finite family of frames and their intertwiners -/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

variable {I : Type*} (g : I → Frames d L)

/-- Coordinates of a finite family of frames and their inverses. -/
def entries (s : Finset ι) : Set (I → L) :=
  ⋃ i ∈ s, (Set.range fun r : Fin (d i) × Fin (d i) => fun t => g t i r.1 r.2) ∪
    (Set.range fun r : Fin (d i) × Fin (d i) => fun t => (g t i)⁻¹ r.1 r.2)

theorem entries_finite (s : Finset ι) : (entries g s).Finite :=
  s.finite_toSet.biUnion fun _ _ => (Set.finite_range _).union (Set.finite_range _)

theorem mem_entries {s : Finset ι} {x : ι} (h : x ∈ s) (i j : Fin (d x)) :
    (fun t => g t x i j) ∈ entries g s :=
  Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨h,Or.inl ⟨(i,j),rfl⟩⟩⟩

theorem inv_mem_entries {s : Finset ι} {x : ι} (h : x ∈ s) (i j : Fin (d x)) :
    (fun t => (g t x)⁻¹ i j) ∈ entries g s :=
  Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨h,Or.inr ⟨(i,j),rfl⟩⟩⟩

namespace Specialization

variable (p : Specialization I L K) {g}

/-- One simultaneous specialization on a finite set of objects. -/
theorem exists_frames (s : Finset ι) (h : entries g s ⊆ p.domain) :
    ∃ a : Frames d K, ∀ x ∈ s, p.MatrixEval (fun t => (g t x).val) (a x).val := by
  classical
  have aux (x : ι) : ∃ a : GL (Fin (d x)) K,
      x ∈ s → p.MatrixEval (fun t => (g t x).val) a.val := by
    by_cases hx : x ∈ s
    · obtain ⟨a,ha⟩ := p.exists_invertible (fun t => g t x)
        (fun i j => h (mem_entries g hx i j)) (fun i j => h (inv_mem_entries g hx i j))
      exact ⟨a,fun _ => ha⟩
    · exact ⟨1,fun e => (hx e).elim⟩
  exact Classical.axiomOfChoice aux

variable [DecidableEq ι] {a : Frames d K} {s : Finset ι}

theorem slot {b : Slot ι} (sub : b.support ⊆ s)
    (h : ∀ x ∈ s, p.MatrixEval (fun t => (g t x).val) (a x).val) :
    p.MatrixEval (fun t => b.matrix (g t)) (b.matrix a) := by
  cases b with
  | unit => exact p.matrix_one
  | single i => exact h i (sub (Finset.mem_singleton_self _))
  | pair i j =>
    intro m n
    exact p.mul (h i (sub (Finset.mem_insert_self _ _)) m.1 n.1)
      (h j (sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) m.2 n.2)

/-- Preserve one intertwining identity, allowing a separate
specialization for the two copies of the scalar matrix. -/
theorem intertwines {M : Type*} [Field M] (b : Arrow d M) (sub : b.support ⊆ s)
    (h : ∀ x ∈ s, p.MatrixEval (fun t => (g t x).val) (a x).val)
    {σ τ : M →+* L} (w : ∀ t, b.Intertwines σ τ (g t))
    {e f : Matrix (Slot.index d b.cod) (Slot.index d b.dom) K}
    (he : p.MatrixEval (fun _ => b.mat.map σ) e) (hf : p.MatrixEval (fun _ => b.mat.map τ) f) :
    b.cod.matrix a * e = f * b.dom.matrix a :=
  p.matrix_eq (p.matrix_mul (p.slot (Finset.subset_union_right.trans sub) h) he)
    (p.matrix_mul hf (p.slot (Finset.subset_union_left.trans sub) h)) w

end Specialization

end CatLib.Affine.MatrixDescent
