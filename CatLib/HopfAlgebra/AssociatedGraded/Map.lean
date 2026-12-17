/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:49:20 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Grading

/-! # The associated graded of a filtered linear map -/

@[expose] public section
noncomputable section

namespace CatLib.SplitGrading
open DirectSum
variable {k V W U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (d : SplitGrading k V) (e : SplitGrading k W) (c : SplitGrading k U)

/-- The map respects the increasing filtrations. -/
def Filtered (f : V →ₗ[k] W) : Prop := ∀ n, ∀ x ∈ d.stage n, f x ∈ e.stage n

/-- The map preserves degree. -/
def Homogeneous (f : V →ₗ[k] W) : Prop := ∀ n, ∀ x ∈ d.part n, f x ∈ e.part n

/-- Keep the degree-preserving block on each summand. -/
def gr (f : V →ₗ[k] W) : V →ₗ[k] W :=
  (DirectSum.toModule k ℕ W (fun i => e.proj i ∘ₗ f ∘ₗ (d.part i).subtype)) ∘ₗ
    (decomposeLinearEquiv d.part).toLinearMap

theorem gr_of_mem (f : V →ₗ[k] W) {n : ℕ} {x : V} (hx : x ∈ d.part n) :
    d.gr e f x = e.proj n (f x) := by
  obtain ⟨x, rfl⟩ := (show ∃ y : d.part n, (y : V) = x from ⟨⟨x, hx⟩, rfl⟩)
  rw [gr, LinearMap.comp_apply, LinearEquiv.coe_coe, decomposeLinearEquiv_apply_coe, toModule_lof]
  rfl

theorem gr_homogeneous (f : V →ₗ[k] W) : d.Homogeneous e (d.gr e f) := by
  intro n x hx
  rw [gr_of_mem _ _ _ hx]
  exact e.proj_mem _ _

theorem filtered_of_part (f : V →ₗ[k] W)
    (h : ∀ n, ∀ x ∈ d.part n, f x ∈ e.stage n) : d.Filtered e f := by
  intro n x hx
  refine d.stage_induction hx ?_ ?_ ?_
  · intro i hi a ha
    exact e.stage_mono hi (h i a ha)
  · simp
  · intro a b ha hb
    rw [map_add]
    exact (e.stage n).add_mem ha hb

theorem filtered_of_homogeneous {f : V →ₗ[k] W} (h : d.Homogeneous e f) : d.Filtered e f :=
  d.filtered_of_part e f fun i x hx => e.le_stage le_rfl (h i x hx)

theorem gr_eq_of_homogeneous {f : V →ₗ[k] W} (h : d.Homogeneous e f) : d.gr e f = f := by
  refine LinearMap.ext fun x => ?_
  induction x using Decomposition.inductionOn d.part with
  | homogeneous x => exact (d.gr_of_mem e f x.property).trans (e.proj_same (h _ _ x.property))
  | zero => simp
  | add _ _ a b => simp [a, b]

/-- The top component depends only on the input modulo the preceding stage. -/
theorem gr_proj {f : V →ₗ[k] W} (h : d.Filtered e f) {n : ℕ} {x : V} (hx : x ∈ d.stage n) :
    d.gr e f (d.proj n x) = e.proj n (f x) := by
  refine d.stage_induction hx ?_ ?_ ?_
  · intro i hi a ha
    rcases hi.eq_or_lt with rfl | hi
    · rw [d.proj_same ha, d.gr_of_mem e f ha]
    · rw [d.proj_ne ha hi.ne, map_zero, e.proj_of_lt (h i a (d.le_stage le_rfl ha)) hi]
  · simp
  · intro _ _ ha hb
    simp only [map_add, ha, hb]

theorem gr_comp {f : V →ₗ[k] W} {g : W →ₗ[k] U} (hf : d.Filtered e f) (hg : e.Filtered c g) :
    d.gr c (g ∘ₗ f) = e.gr c g ∘ₗ d.gr e f := by
  refine LinearMap.ext fun x => ?_
  induction x using Decomposition.inductionOn d.part with
  | homogeneous x =>
    rw [LinearMap.comp_apply, d.gr_of_mem e f x.property, d.gr_of_mem c _ x.property]
    exact (e.gr_proj c hg (hf _ _ (d.le_stage le_rfl x.property))).symm
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]

variable {d e c} in
theorem Filtered.comp {f : V →ₗ[k] W} {g : W →ₗ[k] U} (hg : e.Filtered c g)
    (hf : d.Filtered e f) : d.Filtered c (g ∘ₗ f) := fun i x hx => hg i _ (hf i x hx)

theorem filtered_id : d.Filtered d LinearMap.id := fun _ _ hx => hx

@[simp] theorem gr_id : d.gr d LinearMap.id = LinearMap.id :=
  d.gr_eq_of_homogeneous d fun _ _ hx => hx

/-- Regard the scalar field as concentrated in degree zero. -/
def scalar (k : Type*) [Field k] : SplitGrading k k :=
  ofFiltration (fun _ => ⊤) monotone_const (fun _ => ⟨0, trivial⟩)

@[simp] theorem scalar_stage (k : Type*) [Field k] (n : ℕ) : (scalar k).stage n = ⊤ :=
  congrFun (stage_ofFiltration _ _ _) n

@[simp] theorem scalar_zero (k : Type*) [Field k] : (scalar k).part 0 = ⊤ := by
  rw [← stage_zero, scalar_stage]

theorem scalar_eq_zero {i : ℕ} (hi : i ≠ 0) {a : k} (ha : a ∈ (scalar k).part i) : a = 0 := by
  have h : a ∈ (scalar k).part 0 := by simp
  exact ((scalar k).proj_same ha).symm.trans ((scalar k).proj_ne h (Ne.symm hi))

end CatLib.SplitGrading
