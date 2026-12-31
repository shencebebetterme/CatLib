/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:52:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceCoordinates
public import CatLib.FusionCategory.Frobenius.FiniteRestriction

/-! # Exactness on a prescribed family of elements under specialization -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {I J G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [Group G] {ρ : Representation ℂ G V}
open groupCohomology

theorem range_basis {W : Type} [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W) :
    L.range = Submodule.span ℂ (Set.range fun i => L (base V i)) := by
  rw [← Function.comp_def,Set.range_comp,← Submodule.map_span,(base V).span_eq,Submodule.map_top]

theorem Tracks.fixed_delta (i j : Idx V) :
    Tracks (fun _ : I => entry i j (1 : End ℂ V)) (fun _ _ => entry i j (1 : End ℂ V)) := by
  rw [entry_one]
  split
  · exact Tracks.one
  exact Tracks.zero

def ExactAt (b : cocycles₁ (Rep.of ρ)) (u : I → G) : Prop :=
  ∃ x : V, ∀ i, ρ (u i) x - x = b (u i)

def equations (ρ : Representation ℂ G V) (u : I → G) : V →ₗ[ℂ] (Idx V × I → ℂ) :=
  LinearMap.pi fun i => (coord i.1).comp (ρ (u i.2) - 1)

def values (b : cocycles₁ (Rep.of ρ)) (u : I → G) (i : Idx V × I) : ℂ :=
  coord i.1 (b (u i.2) : V)

theorem exact_iff (b : cocycles₁ (Rep.of ρ)) (u : I → G) :
    ExactAt b u ↔ values b u ∈
      Submodule.span ℂ (Set.range fun i => equations ρ u (base V i)) := by
  rw [← range_basis,LinearMap.mem_range]
  apply exists_congr
  intro w
  constructor
  · intro h
    funext i
    exact congrArg (coord i.1) (h i.2)
  exact fun h i => ext fun j => congrFun h (j,i)

theorem tracks_equations [Group.FG G] (ρ : Representation ℂ G V) (u : I → G) :
    Tracks (fun p : Idx V × Idx V × I => equations ρ u (base V p.1) p.2)
      (fun s p => equations (action s ρ) u (base V p.1) p.2) := by
  let a (j i : Idx V) (g : I) := entry i j (ρ (u g)) - entry i j (1 : End ℂ V)
  let A s (j i : Idx V) (g : I) := entry i j (action s ρ (u g)) - entry i j (1 : End ℂ V)
  have k (j i : Idx V) : Tracks (a j i) (fun s => A s j i) :=
    (((action_tracks ρ) i j).reindex u).sub (Tracks.fixed_delta i j)
  have t (j : Idx V) : Tracks (fun p : Idx V × I => a j p.1 p.2)
      (fun s p => A s j p.1 p.2) := Tracks.assemble (k j)
  apply (Tracks.assemble t).congr
  · intro p
    exact (map_sub (entry p.2.1 p.1) (ρ (u p.2.2)) 1).symm
  intro s p
  exact (map_sub (entry p.2.1 p.1) (action s ρ (u p.2.2)) 1).symm

variable [Group.FG G]

/-- No finiteness hypothesis on the index set or on a subgroup it generates. -/
theorem exact_at (b : cocycles₁ (Rep.of ρ)) (u : I → G) :
    ∀ᶠ s in atTop, ExactAt (cocycle s b) u ↔ ExactAt b u := by
  have k : Tracks (values b u) (fun s => values (cocycle s b) u) :=
    Tracks.assemble (fun i => ((cocycle_tracks b) i).reindex u)
  simp only [exact_iff]
  exact k.columns_iff (tracks_equations ρ u) (equations ρ u).range (fun i => ⟨_,rfl⟩)

theorem along {H : Type} [Group H] (b : cocycles₁ (Rep.of ρ)) (f : H →* G) :
    ∀ᶠ s in atTop, Boundary.TrivialAlong (cocycle s b) f ↔ Boundary.TrivialAlong b f :=
  exact_at b f

theorem nonzero_class (b : cocycles₁ (Rep.of ρ)) :
    ∀ᶠ s in atTop, H1π _ (cocycle s b) ≠ 0 ↔ H1π _ b ≠ 0 := by
  have e {τ : Representation ℂ G V} (c : cocycles₁ (Rep.of τ)) :
      H1π _ c = 0 ↔ ExactAt c id := by
    rw [H1π_eq_zero_iff]
    exact ⟨fun ⟨x,h⟩ => ⟨x,congrFun h⟩,fun ⟨x,h⟩ => ⟨x,funext h⟩⟩
  filter_upwards [exact_at b id] with s h
  exact not_congr ((e _).trans (h.trans (e _).symm))

end CatLib.Frobenius.AlgebraicPoints
