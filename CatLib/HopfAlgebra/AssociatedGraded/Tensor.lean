/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:50:16 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Map
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Data.Finset.NatAntidiagonal

/-! # Total degree on the tensor product of split graded spaces -/

@[expose] public section
noncomputable section

namespace CatLib.SplitGrading
open DirectSum TensorProduct
open scoped TensorProduct
variable {k V W U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (d : SplitGrading k V) (e : SplitGrading k W) (c : SplitGrading k U)

/-- The homogeneous tensors of total degree n. -/
def tensorPart (n : ℕ) : Submodule k (V ⊗[k] W) :=
  Submodule.span k {t | ∃ i j : ℕ, i + j = n ∧
    ∃ x ∈ d.part i, ∃ y ∈ e.part j, t = x ⊗ₜ[k] y}

theorem tmul_mem_tensorPart {x : V} {y : W} {i j : ℕ} (hx : x ∈ d.part i)
    (hy : y ∈ e.part j) : x ⊗ₜ[k] y ∈ d.tensorPart e (i+j) :=
  Submodule.subset_span ⟨i, j, rfl, x, hx, y, hy, rfl⟩

/-- Sum of the bidegree projections on an antidiagonal. -/
def tensorProj (n : ℕ) : Module.End k (V ⊗[k] W) :=
  ∑ p ∈ Finset.antidiagonal n, TensorProduct.map (d.proj p.1) (e.proj p.2)

theorem tensorProj_tmul (n : ℕ) {x : V} {y : W} {i j : ℕ} (hx : x ∈ d.part i)
    (hy : y ∈ e.part j) :
    d.tensorProj e n (x ⊗ₜ[k] y) = if i+j = n then x ⊗ₜ[k] y else 0 := by
  rw [tensorProj, LinearMap.sum_apply]
  have h (p : ℕ × ℕ) (hp : p ≠ (i, j)) :
      TensorProduct.map (d.proj p.1) (e.proj p.2) (x ⊗ₜ[k] y) = 0 := by
    rw [map_tmul]
    by_cases h₁ : i = p.1
    · have h₂ : j ≠ p.2 := fun h₂ => hp (Prod.ext h₁.symm h₂.symm)
      rw [e.proj_ne hy h₂, tmul_zero]
    · rw [d.proj_ne hx h₁, zero_tmul]
  split_ifs with hn
  · rw [Finset.sum_eq_single_of_mem (i,j) (Finset.mem_antidiagonal.mpr hn)
        (fun p _ hp => h p hp), map_tmul, d.proj_same hx, e.proj_same hy]
  · exact Finset.sum_eq_zero fun p hp => h p fun he =>
      hn (Finset.mem_antidiagonal.mp (he ▸ hp))

theorem tensorProj_of_mem (n : ℕ) {m : ℕ} {t : V ⊗[k] W} (ht : t ∈ d.tensorPart e m) :
    d.tensorProj e n t = if m = n then t else 0 := by
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, j, rfl, x, hx, y, hy, rfl⟩ := h
    exact d.tensorProj_tmul e n hx hy
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]; split <;> simp
  | smul r a _ ha => rw [map_smul, ha]; split <;> simp

theorem tensorPart_internal : IsInternal (d.tensorPart e) := by
  apply isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro n
    have h : (⨆ m, ⨆ _ : m ≠ n, d.tensorPart e m) ≤ LinearMap.ker (d.tensorProj e n) := by
      refine iSup_le fun m => iSup_le fun hm t ht => ?_
      rw [LinearMap.mem_ker, d.tensorProj_of_mem e n ht, ite_eq_right hm]
    refine Submodule.disjoint_def.mpr fun t ht hs => ?_
    exact ((d.tensorProj_of_mem e n ht).trans (ite_eq_left rfl)).symm.trans (h hs)
  · refine top_unique fun t ht => ?_
    clear ht
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => exact Submodule.add_mem _ ha hb
    | tmul x y =>
      induction x using Decomposition.inductionOn d.part with
      | zero => simp
      | add x y hx hy => rw [add_tmul]; exact Submodule.add_mem _ hx hy
      | homogeneous x =>
        induction y using Decomposition.inductionOn e.part with
        | zero => simp
        | add x y hx hy => rw [tmul_add]; exact Submodule.add_mem _ hx hy
        | homogeneous y =>
          exact Submodule.mem_iSup_of_mem _ (d.tmul_mem_tensorPart e x.property y.property)

/-- The tensor product with the total grading. -/
def tensor : SplitGrading k (V ⊗[k] W) := ⟨d.tensorPart e, d.tensorPart_internal e⟩

theorem tensor_proj (n : ℕ) : (d.tensor e).proj n = d.tensorProj e n := by
  refine LinearMap.ext fun t => ?_
  induction t using Decomposition.inductionOn (d.tensor e).part with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | homogeneous x =>
    rw [d.tensorProj_of_mem e n x.property]
    split_ifs with h
    · subst n; exact (d.tensor e).proj_same x.property
    · exact (d.tensor e).proj_ne x.property h

theorem tmul_mem_stage {x : V} {y : W} {i j : ℕ} (hx : x ∈ d.stage i) (hy : y ∈ e.stage j) :
    x ⊗ₜ[k] y ∈ (d.tensor e).stage (i+j) := by
  refine d.stage_induction hx ?_ ?_ ?_
  · intro a ha u hu
    refine e.stage_induction hy ?_ ?_ ?_
    · intro b hb v hv
      exact (d.tensor e).le_stage (Nat.add_le_add ha hb) (d.tmul_mem_tensorPart e hu hv)
    · simp
    · intro _ _ h₁ h₂; rw [tmul_add]; exact Submodule.add_mem _ h₁ h₂
  · simp
  · intro _ _ h₁ h₂; rw [add_tmul]; exact Submodule.add_mem _ h₁ h₂

theorem proj_tmul {x : V} {y : W} {i j : ℕ} (hx : x ∈ d.stage i) (hy : y ∈ e.stage j) :
    (d.tensor e).proj (i+j) (x ⊗ₜ[k] y) = d.proj i x ⊗ₜ[k] e.proj j y := by
  rw [tensor_proj, tensorProj, LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem (i,j) (Finset.mem_antidiagonal.mpr rfl)]
  · exact TensorProduct.map_tmul _ _ _ _
  · rintro ⟨a,b⟩ hp hn
    have h : a + b = i + j := Finset.mem_antidiagonal.mp hp
    rw [map_tmul]
    by_cases ha : i < a
    · rw [d.proj_of_lt hx ha, zero_tmul]
    · have hb : j < b := by
        by_contra h'
        exact hn (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rw [e.proj_of_lt hy hb, tmul_zero]

end CatLib.SplitGrading
