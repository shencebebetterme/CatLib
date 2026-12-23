/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:29:57 +08:00
-/
module

public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.Data.Matrix.Basis

/-! # One primitive idempotent from each block of a split semisimple algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical

/-- Representatives of the simple summands via their corners, together with
a resolution of the identity through these idempotents. -/
structure SchurIdempotents (k R : Type*) [Field k] [Ring R] [Algebra k R] where
  n : ℕ
  p : Fin n → R
  idem (i) : p i * p i = p i
  nz (i) : p i ≠ 0
  scalar (i) (x : R) : ∃ c : k, p i * x * p i = c • p i
  orth {i j} (h : i ≠ j) (x : R) : p i * x * p j = 0
  full : ∃ (ι : Type) (_ : Fintype ι) (a : ι → Fin n) (u v : ι → R),
    ∑ t, u t * p (a t) * v t = 1

namespace SchurIdempotents
variable {k R : Type*} [Field k] [Ring R] [Algebra k R]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : R ≃ₐ[k] ∀ i, Matrix (Fin (d i)) (Fin (d i)) k)

def entry (i : Fin n) (a b : Fin (d i)) : R :=
  e.symm (Pi.single i (Matrix.single a b 1))

omit [∀ i, NeZero (d i)] in
theorem entry_mul (i : Fin n) (a b c : Fin (d i)) :
    entry e i a b * entry e i b c = entry e i a c := by
  apply e.injective
  funext j
  by_cases h : j = i
  · subst j
    simp [entry, Matrix.single_mul_single_same]
  · simp [entry,Pi.single_eq_of_ne h]

def ofBlocks : SchurIdempotents k R where
  n := n
  p i := entry e i 0 0
  idem i := entry_mul e i 0 0 0
  nz i h := by
    have w := congrArg (fun x => (e x i) 0 0) h
    simp [entry] at w
  scalar i x := by
    refine ⟨e x i 0 0,e.injective ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simp [entry]
    · simp [entry,Pi.single_eq_of_ne h]
  orth {i j} h x := by
    apply e.injective
    funext l
    by_cases t : l = i
    · subst l
      simp [entry,Pi.single_eq_of_ne h]
    · simp [entry,Pi.single_eq_of_ne t]
  full := by
    refine ⟨Σ i, Fin (d i),inferInstance,Sigma.fst,
      fun t => entry e t.1 t.2 0,fun t => entry e t.1 0 t.2,?_⟩
    simp only [entry_mul,Fintype.sum_sigma]
    apply e.injective
    funext j
    simp only [map_sum,map_one,Finset.sum_apply,Pi.one_apply,entry,AlgEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same,Matrix.sum_single_one]
    · intro i _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp

variable (k R) in
theorem exists_of_semisimple [IsAlgClosed k] [IsSemisimpleRing R] [FiniteDimensional k R] :
    Nonempty (SchurIdempotents k R) := by
  obtain ⟨n,d,h,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k R
  exact ⟨ofBlocks e⟩

end SchurIdempotents
end CatLib
