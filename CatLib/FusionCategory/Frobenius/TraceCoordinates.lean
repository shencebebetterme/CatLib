/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:51:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedCocycles

/-! # Reading semisimplicity from the rows of the trace pairing -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {I J G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem rows_iff (L : I → V →ₗ[ℂ] ℂ) (v : J → V) (f : V →ₗ[ℂ] ℂ) :
    (fun j => f (v j)) ∈ Submodule.span ℂ (Set.range fun i j => L i (v j)) ↔
      ∀ w ∈ Submodule.span ℂ (Set.range v), (∀ i, L i w = 0) → f w = 0 := by
  let p := Submodule.span ℂ (Set.range v)
  constructor
  · intro m w hw van
    obtain ⟨t,c,k⟩ := (mem_columns _ _).mp m
    let d := (∑ i ∈ t, c i • L i) - f
    have h : p ≤ d.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change d (v j) = 0
      simp only [d,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,k,sub_self]
    have e : d w = 0 := h hw
    simpa only [d,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,van,smul_zero,
      Finset.sum_const_zero,zero_sub,neg_eq_zero] using e
  intro h
  have le : (⨅ i, ((L i).domRestrict p).ker) ≤ (f.domRestrict p).ker := by
    intro w hw
    exact h w w.property fun i => (iInf_le (fun i => ((L i).domRestrict p).ker) i) hw
  obtain ⟨c,eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker le)
  apply (mem_columns _ _).mpr
  refine ⟨c.support,c,fun j => ?_⟩
  let z : p := ⟨v j,Submodule.subset_span (Set.mem_range_self j)⟩
  have e := LinearMap.congr_fun eq z
  simp only [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at e
  exact e

variable [Group G]

def traceRows (ρ : Representation ℂ G V) (h g : G) : ℂ := LinearMap.trace ℂ V (ρ h * ρ g)

def traceSpace (ρ : Representation ℂ G V) : End ℂ V →ₗ[ℂ] (G → ℂ) :=
  LinearMap.pi fun g => (LinearMap.trace ℂ V).comp (LinearMap.mulRight ℂ (ρ g))

/-- Every matrix coordinate is a linear combination of translates of
the character precisely when the trace pairing separates the image. -/
theorem ss_iff (ρ : Representation ℂ G V) :
    ρ.IsSemisimpleRepresentation ↔ ∀ i j, (fun g => entry i j (ρ g)) ∈
      Submodule.span ℂ (Set.range (traceRows ρ)) := by
  let T (h : G) := (LinearMap.trace ℂ V).comp (LinearMap.mulLeft ℂ (ρ h))
  rw [semisimple_iff_trace_separates]
  constructor
  · intro sep i j
    apply (rows_iff T (fun g => ρ g) (entry i j)).mpr
    intro w hw van
    let d := (LinearMap.trace ℂ V).comp (LinearMap.mulRight ℂ w)
    have k : Submodule.span ℂ (Set.range ρ) ≤ d.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact van g
    rw [sep w hw (fun _ h => k h),map_zero]
  intro rows w hw van
  apply op_ext
  intro i j
  rw [map_zero]
  exact (rows_iff T (fun g => ρ g) (entry i j)).mp (rows i j) w hw
    (fun g => van (ρ g) (Submodule.subset_span (Set.mem_range_self _)))

theorem Operators.ss {ρ : Representation ℂ G V} {τ : Stage → Representation ℂ G V}
    (h : Operators (fun g => ρ g) (fun s g => τ s g)) :
    ∀ᶠ s in atTop, (τ s).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation := by
  have k : Tracks (fun p : G × G => traceRows ρ p.1 p.2) (fun s p => traceRows (τ s) p.1 p.2) :=
    ((h.reindex Prod.fst).mul (h.reindex Prod.snd)).trace
  have z (i j : Idx V) : ∀ᶠ s in atTop, (fun g => entry i j (τ s g)) ∈
      Submodule.span ℂ (Set.range (traceRows (τ s))) ↔
      (fun g => entry i j (ρ g)) ∈ Submodule.span ℂ (Set.range (traceRows ρ)) :=
    (h i j).columns_iff k (traceSpace ρ).range (fun g => ⟨ρ g,rfl⟩)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (z i)] with s e
  rw [ss_iff,ss_iff]
  exact forall_congr' fun i => forall_congr' (e i)

variable [Group.FG G] (ρ : Representation ℂ G V)

theorem action_ss :
    ∀ᶠ s in atTop, (action s ρ).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation :=
  Operators.ss (ρ := ρ) (τ := fun s => action s ρ) (action_tracks ρ)

theorem restriction_ss {H : Type} [Group H] (f : H →* G) :
    ∀ᶠ s in atTop, Representation.IsSemisimpleRepresentation ((action s ρ).comp f) ↔
      Representation.IsSemisimpleRepresentation (ρ.comp f) :=
  Operators.ss (ρ := ρ.comp f) (τ := fun s => (action s ρ).comp f) ((action_tracks ρ).reindex f)

end CatLib.Frobenius.AlgebraicPoints
