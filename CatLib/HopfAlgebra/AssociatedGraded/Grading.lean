/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:48:09 +08:00
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Order.CompactlyGenerated.Basic

/-! # A split model for an associated graded vector space

Choose complements in any exhaustive increasing filtration indexed by ℕ.
The resulting homogeneous summand at n represents the quotient of stage n
by the preceding stage. This model uses the original ambient vector space
and the diagonal blocks of filtered maps.
-/

@[expose] public section
noncomputable section

namespace CatLib
open DirectSum

/-- An internal nonnegative grading, with no multiplication assumed. -/
structure SplitGrading (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  part : ℕ → Submodule k V
  internal : IsInternal part

namespace SplitGrading
variable {k V W U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (d : SplitGrading k V) (e : SplitGrading k W) (c : SplitGrading k U)

instance : Decomposition d.part := d.internal.chooseDecomposition

/-- The sum of the homogeneous components through degree n. -/
def stage (n : ℕ) : Submodule k V := ⨆ i : Set.Iic n, d.part i

theorem le_stage {i n : ℕ} (h : i ≤ n) : d.part i ≤ d.stage n :=
  le_iSup (fun j : Set.Iic n => d.part j) ⟨i, h⟩

theorem stage_mono : Monotone d.stage :=
  fun _ _ h => iSup_le fun i => d.le_stage (le_trans i.property h)

@[simp] theorem stage_zero : d.stage 0 = d.part 0 := by
  refine le_antisymm (iSup_le fun i => ?_) (d.le_stage le_rfl)
  rw [Nat.eq_zero_of_le_zero i.property]

theorem stage_succ (n : ℕ) : d.stage (n+1) = d.stage n ⊔ d.part (n+1) := by
  refine le_antisymm (iSup_le fun i => ?_)
    (sup_le (d.stage_mono (Nat.le_succ _)) (d.le_stage le_rfl))
  rcases (show i.val ≤ n + 1 from i.property).eq_or_lt with h | h
  · rw [h]; exact le_sup_right
  · exact (d.le_stage (Nat.le_of_lt_succ h)).trans le_sup_left

@[elab_as_elim]
theorem stage_induction {n : ℕ} {x : V} {motive : V → Prop} (hx : x ∈ d.stage n)
    (mem : ∀ i ≤ n, ∀ a ∈ d.part i, motive a)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b)) : motive x :=
  Submodule.iSup_induction (motive := motive) _ hx (fun i => mem i i.property) zero add

/-- The projection to degree n viewed as an endomorphism. -/
def proj (n : ℕ) : Module.End k V :=
  (d.part n).subtype ∘ₗ DirectSum.component k ℕ (fun i => d.part i) n ∘ₗ
    (decomposeLinearEquiv d.part).toLinearMap

theorem proj_mem (n : ℕ) (x : V) : d.proj n x ∈ d.part n :=
  (decompose d.part x n).property

theorem proj_same {n : ℕ} {x : V} (hx : x ∈ d.part n) : d.proj n x = x :=
  decompose_of_mem_same d.part hx

theorem proj_ne {m n : ℕ} {x : V} (hx : x ∈ d.part m) (hmn : m ≠ n) : d.proj n x = 0 :=
  decompose_of_mem_ne d.part hx hmn

theorem proj_of_lt {m n : ℕ} {x : V} (hx : x ∈ d.stage m) (hmn : m < n) : d.proj n x = 0 := by
  refine d.stage_induction hx ?_ ?_ ?_
  · intro i hi a ha
    exact d.proj_ne ha (hi.trans_lt hmn).ne
  · exact map_zero _
  · intro _ _ ha hb
    simp [ha, hb]

theorem eq_of_proj_eq {x y : V} (h : ∀ n, d.proj n x = d.proj n y) : x = y :=
  (decompose d.part).injective (DFinsupp.ext fun n => Subtype.ext (h n))

/-- Every vector has bounded degree. -/
theorem exhaustive (x : V) : ∃ n, x ∈ d.stage n := by
  induction x using Decomposition.inductionOn d.part with
  | zero => exact ⟨0, (d.stage 0).zero_mem⟩
  | homogeneous x => exact ⟨_, d.le_stage le_rfl x.property⟩
  | add x y hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨max i j, (d.stage _).add_mem (d.stage_mono (le_max_left _ _) hi)
      (d.stage_mono (le_max_right _ _) hj)⟩

/-- Every exhaustive increasing filtration over a field can be split. -/
theorem exists_of_filtration (F : ℕ → Submodule k V) (hm : Monotone F)
    (ht : ∀ x, ∃ n, x ∈ F n) : ∃ d : SplitGrading k V, d.stage = F := by
  choose D hdis heq using fun n => IsModularLattice.exists_disjoint_and_sup_eq (hm (Nat.le_succ n))
  let p : ℕ → Submodule k V := fun n => Nat.casesOn n (F 0) D
  have hp (n) : p n ≤ F n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_sup_right.trans (heq n).le
  have hi : iSupIndep p := by
    refine iSupIndep_iff_supIndep.mpr fun s => ?_
    induction s using Finset.induction_on_max with
    | empty => exact Finset.supIndep_empty _
    | insert n s h ih =>
      apply ih.insert
      cases n with
      | zero =>
        have : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero i) (h i hi)
        simp [this]
      | succ n =>
        exact (hdis n).symm.mono_right (Finset.sup_le fun i hi =>
          (hp i).trans (hm (Nat.le_of_lt_succ (h i hi))))
  have hs : iSup p = ⊤ := by
    have h (n) : F n ≤ iSup p := by
      induction n with
      | zero => exact le_iSup p 0
      | succ n ih => rw [← heq n]; exact sup_le ih (le_iSup p (n+1))
    refine top_unique fun x _ => ?_
    obtain ⟨n, hn⟩ := ht x
    exact h n hn
  let d : SplitGrading k V := ⟨p, isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs⟩
  refine ⟨d, funext fun n => ?_⟩
  induction n with
  | zero => exact d.stage_zero
  | succ n ih => rw [d.stage_succ, ih]; exact heq n

/-- Choose a split model for the associated graded. -/
def ofFiltration (F : ℕ → Submodule k V) (hm : Monotone F) (ht : ∀ x, ∃ n, x ∈ F n) :
    SplitGrading k V := (exists_of_filtration F hm ht).choose

theorem stage_ofFiltration (F : ℕ → Submodule k V) (hm : Monotone F) (ht : ∀ x, ∃ n, x ∈ F n) :
    (ofFiltration F hm ht).stage = F := (exists_of_filtration F hm ht).choose_spec

end SplitGrading
end CatLib
