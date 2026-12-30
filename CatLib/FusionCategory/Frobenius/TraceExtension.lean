/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:18:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuotientTests
public import CatLib.FusionCategory.Frobenius.FiberCongruence
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Extension of trace functions to a profinite group

The algebraic closure of a local field need not be complete. All
tested values belong to the image of a single number field. Extend
the function inside the finite local extension that they generate.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set Filter Topology
set_option backward.isDefEq.respectTransparency false

variable {A K : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [PseudoMetricSpace K] {D : Set A}

/-- A single coset size works for all pairs of test points. -/
def CosetUniform (D : Set A) (f : D → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : OpenNormalSubgroup A, ∀ x y : D, x.val⁻¹ * y.val ∈ N →
    dist (f x) (f y) < ε

variable {f : D → K}

private theorem coset_nhds (N : OpenNormalSubgroup A) (x : A) :
    {y : D | x⁻¹ * y.val ∈ N} ∈ comap (Subtype.val : D → A) (𝓝 x) := by
  apply mem_comap.mpr
  let U := (fun z : A => x⁻¹ * z) ⁻¹' (N : Set A)
  have op : IsOpen U := N.isOpen.preimage (continuous_const.mul continuous_id)
  refine ⟨U,op.mem_nhds ?_,Subset.rfl⟩
  change x⁻¹ * x ∈ N
  rw [inv_mul_cancel]
  exact N.one_mem

namespace CosetUniform

theorem continuous (h : CosetUniform D f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨N,b⟩ := h ε pos
  have a := coset_nhds (D := D) N x.val
  rw [← nhds_induced] at a
  filter_upwards [a] with y hy
  rw [dist_comm]
  exact b x y hy

theorem cauchy (h : CosetUniform D f) (d : Dense D) (x : A) :
    Cauchy (map f (comap (Subtype.val : D → A) (𝓝 x))) := by
  have := d.isDenseInducing_val.comap_nhds_neBot x
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε pos
  obtain ⟨N,b⟩ := h ε pos
  refine ⟨_,image_mem_map (coset_nhds N x),?_⟩
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  apply b
  have e : (x⁻¹ * y.val)⁻¹ * (x⁻¹ * z.val) ∈ N := N.mul_mem (N.inv_mem hy) hz
  simpa [mul_assoc] using e

theorem extend [CompleteSpace K] [T2Space K] (h : CosetUniform D f) (d : Dense D) :
    ∃ g : A → K, Continuous g ∧ ∀ x : D, g x = f x :=
  ⟨d.isDenseInducing_val.extend f,
    d.isDenseInducing_val.continuous_extend fun x => CompleteSpace.complete (h.cauchy d x),
    d.isDenseInducing_val.extend_eq h.continuous⟩

theorem adic {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    (g : A → ℂ) (d : Dense D) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (field : ∀ x ∈ D, g x ∈ E) (h : CosetUniform D fun x => ι (g x)) :
    ∃ F : A → ℂ, Continuous (fun x => ι (F x)) ∧ ∀ x ∈ D, F x = g x := by
  obtain ⟨L,_,sub⟩ := local_trace_field ι E
  have : CompleteSpace L := FiniteDimensional.complete ℚ_[ℓ] L
  let t (x : D) : L := ⟨ι (g x),sub _ (field x x.property)⟩
  have a : CosetUniform D t := h
  obtain ⟨u,c,e⟩ := a.extend d
  refine ⟨fun x => ι.symm (u x),?_,fun x hx => ?_⟩
  · simp only [RingEquiv.apply_symm_apply]
    exact continuous_subtype_val.comp c
  change ι.symm (u (⟨x,hx⟩ : D)) = _
  rw [e]
  exact ι.symm_apply_apply _

end CosetUniform

end CatLib.Frobenius.External.Companion
