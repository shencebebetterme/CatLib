/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:30:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterCounting

/-! # Matrix coefficients at a coefficient embedding

All linear tests are taken over ℂ before changing place. Thus a
continuous family and its derivatives can be handled without putting
a second topology on the original complex vector space.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module

variable {U V W X Y I : Type}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {L : Type} [NormedField L] {κ : ℂ →+* L}

def PlaceBounded (κ : ℂ →+* L) (u : X → U) : Prop :=
  ∀ f : Dual ℂ U, ∃ C : ℝ, ∀ x, ‖κ (f (u x))‖ ≤ C

theorem PlaceBounded.of_tests [FiniteDimensional ℂ U] {u : X → U}
    (f : I → Dual ℂ U) (separate : ∀ z, (∀ i, f i z = 0) → z = 0)
    (h : ∀ i, ∃ C : ℝ, ∀ x, ‖κ (f i (u x))‖ ≤ C) : PlaceBounded κ u := by
  intro g
  have mem : g ∈ Submodule.span ℂ (Set.range f) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro z hz
    rw [separate z ((Submodule.mem_iInf _).mp hz)]
    exact Submodule.zero_mem _
  induction mem using Submodule.span_induction with
  | mem _ h' => obtain ⟨i,rfl⟩ := h'; exact h i
  | zero => exact ⟨0,fun _ => by simp⟩
  | add p q _ _ a b =>
    obtain ⟨C,hC⟩ := a
    obtain ⟨D,hD⟩ := b
    exact ⟨C+D,fun x => by
      rw [LinearMap.add_apply,map_add]
      exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  | smul c p _ a =>
    obtain ⟨C,hC⟩ := a
    exact ⟨‖κ c‖*C,fun x => by
      rw [LinearMap.smul_apply,smul_eq_mul,map_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩

theorem PlaceBounded.map {u : X → U} (hu : PlaceBounded κ u) (f : U →ₗ[ℂ] V) :
    PlaceBounded κ (fun x => f (u x)) := fun g => hu (g.comp f)

theorem PlaceBounded.comp {u : X → U} (hu : PlaceBounded κ u) (p : Y → X) :
    PlaceBounded κ (fun y => u (p y)) := by
  intro f
  obtain ⟨C,hC⟩ := hu f
  exact ⟨C,fun y => hC (p y)⟩

/-- A bound on the character is enough for every matrix entry, even
for a direct sum of irreducible representations. -/
theorem bounded_of_trace {G : Type} [Group G] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) [σ.IsSemisimpleRepresentation]
    (h : ∃ C : ℝ, ∀ g, ‖κ (character σ g)‖ ≤ C) : PlaceBounded κ σ := by
  let P := Submodule.span ℂ (Set.range σ)
  let t (g : G) : Dual ℂ P :=
    (LinearMap.trace ℂ V).comp ((LinearMap.mulLeft ℂ (σ g)).comp P.subtype)
  let u (g : G) : P := ⟨σ g,Submodule.subset_span (Set.mem_range_self g)⟩
  suffices PlaceBounded κ u from this.map P.subtype
  apply PlaceBounded.of_tests t
  · intro z hz
    exact Subtype.ext (Constituent.trace_basis_separates σ id rfl z.property hz)
  intro g
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun a => ?_⟩
  change ‖κ (LinearMap.trace ℂ V (σ g * σ a))‖ ≤ C
  rw [← map_mul]
  exact hC _

variable [TopologicalSpace X] [TopologicalSpace Y]

def PlaceContinuous (κ : ℂ →+* L) (u : X → U) : Prop :=
  ∀ f : Dual ℂ U, Continuous fun x => κ (f (u x))

theorem PlaceContinuous.of_tests [FiniteDimensional ℂ U] {u : X → U}
    (f : I → Dual ℂ U) (separate : ∀ z, (∀ i, f i z = 0) → z = 0)
    (h : ∀ i, Continuous fun x => κ (f i (u x))) : PlaceContinuous κ u := by
  intro g
  have mem : g ∈ Submodule.span ℂ (Set.range f) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro z hz
    rw [separate z ((Submodule.mem_iInf _).mp hz)]
    exact Submodule.zero_mem _
  induction mem using Submodule.span_induction with
  | mem _ h' => obtain ⟨i,rfl⟩ := h'; exact h i
  | zero => simp only [LinearMap.zero_apply, map_zero]; exact continuous_const
  | add p q _ _ a b => simpa only [LinearMap.add_apply,map_add] using! a.add b
  | smul c p _ a =>
    simpa only [LinearMap.smul_apply,smul_eq_mul,map_mul] using!
      (continuous_const (y := κ c)).mul a

theorem PlaceContinuous.map {u : X → U} (hu : PlaceContinuous κ u) (f : U →ₗ[ℂ] V) :
    PlaceContinuous κ (fun x => f (u x)) := fun g => hu (g.comp f)

theorem PlaceContinuous.comp {u : X → U} (hu : PlaceContinuous κ u) {p : Y → X}
    (hp : Continuous p) : PlaceContinuous κ (fun y => u (p y)) := fun g => (hu g).comp hp

theorem PlaceContinuous.bounded [CompactSpace X] {u : X → U} (hu : PlaceContinuous κ u) :
    PlaceBounded κ u := by
  intro f
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hu f).continuousOn
  exact ⟨C,fun x => hC x (Set.mem_univ _)⟩

theorem PlaceContinuous.bilinear [FiniteDimensional ℂ U] {u : X → U} {v : X → V}
    (hu : PlaceContinuous κ u) (hv : PlaceContinuous κ v) (m : U →ₗ[ℂ] V →ₗ[ℂ] W) :
    PlaceContinuous κ (fun x => m (u x) (v x)) := by
  intro f
  let b := Module.finBasis ℂ U
  have e (x : X) : κ (f (m (u x) (v x))) =
      ∑ i, κ (b.coord i (u x)) * κ (f (m (b i) (v x))) := by
    conv_lhs => rw [← b.sum_repr (u x)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      map_mul,Basis.coord_apply]
  simp_rw [e]
  exact continuous_finsetSum _ fun i _ => (hu _).mul (hv (f.comp (m _)))

theorem PlaceContinuous.mul [FiniteDimensional ℂ V] {u v : X → End ℂ V}
    (hu : PlaceContinuous κ u) (hv : PlaceContinuous κ v) :
    PlaceContinuous κ (fun x => u x * v x) :=
  hu.bilinear hv (LinearMap.mul ℂ _)

end CatLib.Frobenius.External.Companion
