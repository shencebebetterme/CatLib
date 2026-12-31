/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:38:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CloseActions

/-! # Infinite families required by a failure of boundary detection -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association

open Sphere Hodge Hodge.Weighted groupCohomology
variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

open External Boundary Constituent

variable {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F]

theorem translate_span (t : Testing κ p r n D f σ) (c : PlaceContinuous κ.toRingHom ρ) (j : ℕ) :
    Submodule.span ℂ (Set.range (translate σ ρ j)) =
      Submodule.span ℂ (Set.range (discrete ρ)) := by
  have d : PlaceContinuous κ.toRingHom (ρ.comp (Pencil.power σ.toMonoidHom j)) :=
    Orbit.cont c σ j ⟨j,by omega⟩
  rw [translate,← span_discrete d]
  refine Eq.trans ?_ (span_discrete c)
  apply congrArg (Submodule.span ℂ)
  refine Set.Subset.antisymm (Set.range_comp_subset_range (Pencil.power σ.toMonoidHom j) ρ) ?_
  rintro _ ⟨g,rfl⟩
  obtain ⟨x,rfl⟩ := t.onto.iterate j g
  exact ⟨x,by rw [MonoidHom.comp_apply,Pencil.power_iterate]; rfl⟩

theorem translate_simple (t : Testing κ p r n D f σ) (c : PlaceContinuous κ.toRingHom ρ)
    (i : (discrete ρ).IsIrreducible) (j : ℕ) : (translate σ ρ j).IsIrreducible := by
  have sur : Surjective (Pencil.power σ.toMonoidHom j) := by
    intro g
    obtain ⟨x,rfl⟩ := t.onto.iterate j g
    exact ⟨x,Pencil.power_iterate _ _ _⟩
  have e : DenseRange ((Pencil.power σ.toMonoidHom j).comp
      (External.Companion.incl (Ordered r n))) := by
    have cont : Continuous (Pencil.power σ.toMonoidHom j) := by
      rw [show (Pencil.power σ.toMonoidHom j : GroupOf r n → GroupOf r n) = σ^[j]
        from funext (Pencil.power_iterate _ _)]
      exact σ.continuous.iterate _
    exact sur.denseRange.comp (incl_dense _) cont
  have l : ρ.IsIrreducible := irreducible_of_pull (External.Companion.incl _) i
  exact irreducible_pull_dense (σ := ρ)
    (s := (Pencil.power σ.toMonoidHom j).comp (External.Companion.incl _)) c e l

variable [FiniteDimensional ℂ V]

/-- For an aperiodic semisimple system, the traces at some single
element have infinite range under this operator. -/
theorem varying_trace (t : Testing κ p r n D f σ) (q : D.GoodPrime p)
    (ne : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ) (b : Avoids κ p ρ)
    (s : (discrete ρ).IsSemisimpleRepresentation) (h : ¬ PeriodicComparison (discrete ρ)) :
    ∃ g, (Set.range fun j => character (translate σ ρ j) g).Infinite := by
  have := ordered_fg r n
  by_contra! no
  exact h ⟨ℓ,‹_›,κ,p,D,f,σ,t,q,ne,ρ,c,rfl,b,
    (returns_iff ((discrete_ss c).mpr s) c t.onto).mpr no⟩

/-- A failed fan test persists after every iterate of an action chosen
to act trivially on any given finite quotient. -/
theorem fan_variations (a : WeightedOrdered r n) (hr : 0 < r)
    (c : PlaceContinuous κ.toRingHom ρ) (z : GroupOf r n →ₜ* F)
    (s : (discrete ρ).IsSemisimpleRepresentation) (bad : ¬ FanDetection (discrete ρ)) :
    ∃ (σ : GroupOf r n →ₜ* GroupOf r n) (g : Ordered r n),
      (∀ x, z (σ x) = z x) ∧
      (Set.range fun j => character (translate σ ρ j) g).Infinite ∧
        ∀ j, ¬ FanDetection (translate σ ρ j) ∧
          (translate σ ρ j).IsSemisimpleRepresentation ∧
          ((discrete ρ).IsIrreducible → (translate σ ρ j).IsIrreducible) ∧
          Submodule.span ℂ (Set.range (translate σ ρ j)) =
            Submodule.span ℂ (Set.range (discrete ρ)) ∧
          ∀ u v, u ≤ v → v ≤ n → ∃ L : End ℂ V, IsUnit L ∧
            L * translate σ ρ j (meridian r n u v) = discrete ρ (meridian r n u v) * L := by
  obtain ⟨p,D,f,σ,t,q,ne,b,o⟩ := a.close_action c z
  obtain ⟨g,k⟩ := varying_trace t q ne c b s (fun w => bad (w.fan hr s))
  refine ⟨σ,g,o,k,fun j => ⟨t.fan_iterate c bad j,?_,fun i => translate_simple t c i j,
    translate_span t c j,?_⟩⟩
  · exact (RepresentationTheory.semisimple_iff_of_span_eq _ _ (translate_span t c j)).mpr s
  intro u v uv vn
  obtain ⟨x,e⟩ := t.meridian_conjugate uv vn j
  refine ⟨ρ x,(Group.isUnit x).map ρ,?_⟩
  rw [translate_apply,← map_mul,e,map_mul]
  rfl

end Association

end CatLib.Frobenius.Growth
