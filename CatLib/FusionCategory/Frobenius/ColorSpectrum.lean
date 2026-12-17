/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:29:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedSupport
public import Mathlib.Algebra.DirectSum.Decomposition

/-! # Recovering a content grading from color dilations

Multiplying every occurrence of color i by 2 acts on a tensor of
content c by 2^(c i). Distinct contents give independent simultaneous
eigenspaces, including on infinite dimensional spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory Limits BraidCoinvariants
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {I M : Type*} [AddCommGroup M] [Module ℂ M] (T : I → Module.End ℂ M)

def space (c : I → ℕ) : Submodule ℂ M where
  carrier := {x | ∀ i, T i x = (2 : ℂ) ^ c i • x}
  zero_mem' i := by rw [map_zero, smul_zero]
  add_mem' hx hy i := by rw [map_add, hx i, hy i, smul_add]
  smul_mem' r _ hx i := by rw [map_smul, hx i, smul_comm]

theorem mem_space {c : I → ℕ} {x : M} :
    x ∈ space T c ↔ ∀ i, T i x = (2 : ℂ) ^ c i • x := Iff.rfl

theorem independent : iSupIndep (space T) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert d s hd ih =>
    intro v hv hz
    have hs (c) (hc : c ∈ s) : v c = 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (show c ≠ d by rintro rfl; contradiction)
      let a := (2 : ℂ) ^ d i
      let w := fun b => T i (v b) - a • v b
      have hw (b) (hb : b ∈ insert d s) :
          w b = ((2 : ℂ) ^ b i - a) • v b := by
        rw [sub_smul, ← (mem_space T).mp (hv b hb) i]
      have hsum : ∑ b ∈ s, w b = 0 := by
        have e : ∑ b ∈ insert d s, w b = 0 := by
          rw [show (∑ b ∈ insert d s, w b) =
              T i (∑ b ∈ insert d s, v b) - a • ∑ b ∈ insert d s, v b by
                rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib],
            hz, map_zero, smul_zero, sub_zero]
        rw [Finset.sum_insert hd, hw d (Finset.mem_insert_self _ _), show (2 : ℂ) ^ d i - a = 0
          from sub_self _, zero_smul, zero_add] at e
        exact e
      have he := ih w (fun b hb => by
        rw [hw b (Finset.mem_insert_of_mem hb)]
        exact (space T b).smul_mem _ (hv b (Finset.mem_insert_of_mem hb))) hsum c hc
      rw [hw c (Finset.mem_insert_of_mem hc)] at he
      have hn : (2 : ℂ) ^ c i ≠ a := by
        intro h
        apply hi
        apply (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective
        unfold a at h
        exact_mod_cast h
      exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | h
    · rwa [Finset.sum_insert hd, Finset.sum_eq_zero hs, add_zero] at hz
    · exact hs c h

def Spans : Prop := iSup (space T) = ⊤

@[instance_reducible] def decomposition (h : Spans T) : DirectSum.Decomposition (space T) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (independent T) h).chooseDecomposition

def project (h : Spans T) (c : I → ℕ) : M →ₗ[ℂ] M :=
  letI := decomposition T h
  (space T c).subtype.comp ((DirectSum.component ℂ _ _ c).comp
    (DirectSum.decomposeLinearEquiv (space T)).toLinearMap)

theorem project_mem (h : Spans T) (c : I → ℕ) (x : M) : project T h c x ∈ space T c :=
  letI := decomposition T h
  (DirectSum.decompose (space T) x c).property

theorem project_fixed (h : Spans T) {c : I → ℕ} {x : M} (hx : x ∈ space T c) :
    project T h c x = x :=
  letI := decomposition T h
  DirectSum.decompose_of_mem_same (space T) hx

theorem project_ne (h : Spans T) {c d : I → ℕ} (hd : c ≠ d) {x : M} (hx : x ∈ space T d) :
    project T h c x = 0 :=
  letI := decomposition T h
  DirectSum.decompose_of_mem_ne (space T) hx hd.symm

theorem sum_project (h : Spans T) (x : M) :
    ∃ s : Finset (I → ℕ), ∑ c ∈ s, project T h c x = x :=
  letI := decomposition T h
  ⟨_, DirectSum.sum_support_decompose (space T) x⟩

variable {N : Type*} [AddCommGroup N] [Module ℂ N] (U : I → Module.End ℂ N)

theorem map_mem (f : M →ₗ[ℂ] N) (hf : ∀ i x, f (T i x) = U i (f x))
    {c : I → ℕ} {x : M} (hx : x ∈ space T c) : f x ∈ space U c := by
  intro i
  rw [← hf, (mem_space T).mp hx i, map_smul]

/-- Components of a cycle are cycles. No spanning assumption in the
target of the differential is needed. -/
theorem project_ker (h : Spans T) (f : M →ₗ[ℂ] N) (hf : ∀ i x, f (T i x) = U i (f x))
    {x : M} (hx : f x = 0) (c : I → ℕ) : f (project T h c x) = 0 := by
  let := decomposition T h
  let s := (DirectSum.decompose (space T) x).support
  by_cases hc : c ∈ s
  · have eq : ∑ d ∈ s, project T h d x = x := DirectSum.sum_support_decompose (space T) x
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (space U)).mp (independent U)
      s (fun d => f (project T h d x))
      (fun d _ => map_mem T U f hf (project_mem T h d x))
      (by rw [← map_sum, eq, hx]) c hc
  · have e : DirectSum.decompose (space T) x c = 0 := by
      exact not_ne_iff.mp (fun he => hc (DFinsupp.mem_support_iff.mpr he))
    change f ((DirectSum.decompose (space T) x c).val) = 0
    rw [e]
    exact map_zero f

/-- A simultaneous eigenspace decomposition compatible with multiplication
gives the multigrading used in the support argument. -/
def grading [Fintype I] {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] (F : I → C) [HasBiproduct F]
    [Module (InvariantAlgebra (⨁ F)) M] (h : Spans T)
    (hs : ∀ {c d} {r : InvariantAlgebra (⨁ F)} {x : M}, HasInvariantContent F c r →
      x ∈ space T d → r • x ∈ space T (c + d)) : ContentGrading F M where
  project c := (project T h c).toAddMonoidHom
  finite := sum_project T h
  idempotent c x := project_fixed T h (project_mem T h c x)
  orthogonal hd x := project_ne T h hd (project_mem T h _ x)
  smul := by
    intro c d r x hr hx
    have he := project_mem T h d x
    change project T h d x = x at hx
    rw [hx] at he
    exact project_fixed T h (hs hr he)

end CatLib.Frobenius.ColoredBraid.Dilation
