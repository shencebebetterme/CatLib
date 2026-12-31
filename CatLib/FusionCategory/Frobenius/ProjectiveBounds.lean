/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:04:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FormalCharts
public import Mathlib.Data.Fintype.Order
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Degree bounds on charts in a projective embedding -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k K I : Type} [Field k] [Field K] [Algebra k K] {w : I → K}
    {U : I → Subring K} {T : I → I → Subring K} {x y : K} {d m : ℕ}

def affine (k : Type) [Field k] [Algebra k K] (w : I → K) (i : I) : Subalgebra k K :=
  Algebra.adjoin k (range fun j => w j / w i)

def forms (k : Type) [Field k] [Algebra k K] (w : I → K) (d : ℕ) : Submodule k K :=
  Submodule.span k (range w) ^ d

theorem ratio (k : Type) [Field k] [Algebra k K] (w : I → K) (i j : I) :
    w j / w i ∈ affine k w i := Algebra.subset_adjoin ⟨j,rfl⟩

theorem small (h : x ∈ forms k w d) (i : I) : x / w i ^ d ∈ affine k w i := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap c =>
    rw [pow_zero,div_one]
    exact (affine k w i).algebraMap_mem c
  | add x y _ _ _ h g => rw [add_div]; exact add_mem h g
  | mem_mul y hy d x _ h =>
    rw [pow_succ',← div_mul_div_comm]
    refine mul_mem ?_ h
    induction hy using Submodule.span_induction with
    | mem _ u => obtain ⟨j,rfl⟩ := u; exact ratio _ _ _ _
    | zero => simp
    | add _ _ _ _ a b => rw [add_div]; exact add_mem a b
    | smul c _ _ a => rw [smul_div_assoc]; exact Submodule.smul_mem (affine k w i).toSubmodule c a

theorem form_mul (hx : x ∈ forms k w d) (hy : y ∈ forms k w m) :
    x*y ∈ forms k w (d+m) := by
  unfold forms at *
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

theorem form_mul_coord (hx : x ∈ forms k w d) (i : I) (m : ℕ) :
    x * w i ^ m ∈ forms k w (d+m) :=
  form_mul hx (Submodule.pow_mem_pow _ (Submodule.subset_span (mem_range_self i)) m)

open MvPolynomial in
theorem eval_forms (w : I → K) (d : ℕ) :
    (homogeneousSubmodule I k d).map (aeval w).toLinearMap = forms k w d := by
  rw [← homogeneousSubmodule_one_pow,Submodule.map_pow,homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span,← Set.range_comp]
  simp [forms,comp_def]

def Bounded (w : I → K) (U : I → Subring K) (d : ℕ) (x : K) : Prop :=
  ∀ i, x / w i ^ d ∈ U i

structure Cover (k : Type) [Field k] [Algebra k K] (w : I → K)
    (U : I → Subring K) (T : I → I → Subring K) : Prop where
  nz : ∀ i, w i ≠ 0
  base : ∀ i, (affine k w i).toSubring ≤ U i
  right : ∀ i j, U j ≤ T i j
  clear : ∀ i j, ∀ x ∈ T i j, ∃ n : ℕ, (w j / w i)^n * x ∈ U i
  finite : ∀ i, ∃ s : Finset K, (↑s : Set K) ⊆ U i ∧
    ∀ x ∈ U i, x ∈ Submodule.span (affine k w i) (↑s : Set K)

namespace Cover

variable (C : Cover k w U T)
include C

theorem reindex {J : Type} {e : J → I} (he : Surjective e) :
    Cover k (w ∘ e) (U ∘ e) (fun i j => T (e i) (e j)) := by
  have eq (j) : affine k (w ∘ e) j = affine k w (e j) := by
    unfold affine
    congr 1
    change range ((fun t => w t / w (e j)) ∘ e) = _
    rw [Set.range_comp,he.range_eq,image_univ]
  refine ⟨fun j => C.nz _,fun j => ?_,fun _ _ => C.right _ _,
    fun _ _ => C.clear _ _,fun j => ?_⟩
  · rw [eq]; exact C.base _
  rw [eq]
  exact C.finite _

theorem multiply (h : Bounded w U d x) (g : y ∈ forms k w m) :
    Bounded w U (d+m) (x*y) := by
  intro i
  rw [pow_add,← div_mul_div_comm]
  exact (U i).mul_mem (h i) (C.base i (small g i))

variable [Finite I]

theorem extend (i : I) (hx : x ∈ U i) :
    ∃ N : ℕ, ∀ d ≥ N, Bounded w U d (w i ^ d * x) := by
  choose n hn using fun j => C.clear j i x (C.right _ _ hx)
  obtain ⟨N,hN⟩ := Finite.exists_le n
  refine ⟨N,fun d hd j => ?_⟩
  have h := (U j).mul_mem ((U j).pow_mem (C.base j (ratio k w j i)) (d-n j)) (hn j)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ((hN j).trans hd),div_pow,div_mul_eq_mul_div] at h
  exact h

theorem generators :
    ∃ (J : Type) (_ : Fintype J) (m : ℕ) (a : J → K),
      (∀ j, Bounded w U m (a j)) ∧
      ∀ i, ∀ x ∈ U i, w i ^ m * x ∈ Submodule.span (affine k w i) (range a) := by
  let _ := Fintype.ofFinite I
  choose s h hs using C.finite
  let J := Σ i, (s i : Type)
  choose N hN using fun j : J => C.extend j.1 (h j.1 j.2.property)
  obtain ⟨m,hm⟩ := Finite.exists_le N
  let a (j : J) := w j.1 ^ m * j.2.val
  refine ⟨J,inferInstance,m,a,fun j => hN j m (hm j),fun i x hx => ?_⟩
  replace hx := hs i x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (show _ ∈ range a from ⟨⟨i,y,hy⟩,rfl⟩)
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ u v => rw [mul_add]; exact add_mem u v
  | smul c _ _ u => rw [mul_smul_comm]; exact Submodule.smul_mem _ c u

end Cover

end CatLib.Frobenius.External.Companion.Specialization
