/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:42:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionPair

/-! # Removing scalar plus rank-one pairs from the interval test

Only words whose every letter has a noncommuting partner can require
a trace test. For a word supported on two twists it suffices that one
is a rank-one perturbation of a root of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open ArtinBraid ColoredBraid External Sphere Constituent Module RankOneUpdate
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]

namespace External
variable (ρ : Representation ℂ (stabilizer w) V)

/-- Words still requiring a trace calculation. -/
def NeedsTrace (l : List (stabilizer w)) : Prop :=
  (∀ x ∈ l, ∃ y ∈ l, ¬ Commute x y) ∧
  ¬ ∃ x ∈ intervalGenerators w, ∃ y ∈ intervalGenerators w,
    (∀ g ∈ l, g = x ∨ g = y) ∧ ScalarPlusRankOne (ρ y)

theorem constant_word {G : Type} [Group G] {l : List G} (con : ConnectedSupport l)
    {x} (hx : x ∈ l) (comm : ∀ y ∈ l, Commute x y) : l.prod = x^l.length := by
  have eq (g) (hg : g ∈ l) : g = x := by
    by_contra ne
    have a : ({x} : Finset _) ⊂ l.toFinset := by
      refine ⟨Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hx),fun le => ne ?_⟩
      exact Finset.mem_singleton.mp (le (List.mem_toFinset.mpr hg))
    obtain ⟨u,hu,v,hv,h⟩ := con _ _ a (Finset.erase_ssubset (List.mem_toFinset.mpr hx)) (by
      intro y hy
      by_cases e : y = x
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr e)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,hy⟩))
    rw [Finset.mem_singleton.mp hu] at h
    exact h (comm v (List.mem_toFinset.mp (Finset.mem_erase.mp hv).2))
  clear con hx comm
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons,eq _ List.mem_cons_self,ih (fun y hy => eq _ (List.mem_cons_of_mem _ hy)),
      List.length_cons,pow_succ']

def ReducedTraces : Prop :=
  ∀ l : List (stabilizer w), 3 ≤ l.length → ConnectedSupport l → (∀ g ∈ l, g ∈ intervalGenerators w) →
    NeedsTrace ρ l → IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod))

theorem interval_traces_iff_reduced (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) :
    IntervalTraces ρ ↔ ReducedTraces ρ := by
  refine ⟨fun h l hl c gen _ => h l hl c gen,?_⟩
  intro h l hl c gen
  by_cases active : ∀ x ∈ l, ∃ y ∈ l, ¬ Commute x y
  · apply Classical.byContradiction
    intro bad
    have witness := not_not.mp (fun ne => bad (h l hl c gen ⟨active,ne⟩))
    obtain ⟨x,hx,y,hy,cover,ry⟩ := witness
    have prod : QuasiUnipotent ρ (x*y) := quasi_product q (intervalGenerators_pair w hx hy)
    exact bad (trace_pair_quasi ρ (q x (intervalGenerators_twist w hx))
      (q y (intervalGenerators_twist w hy)) ry prod l cover)
  push Not at active
  obtain ⟨x,hx,comm⟩ := active
  rw [constant_word c hx comm,map_pow]
  exact trace_pow_isIntegral_of_integral_eigenvalues (ρ x)
    (fun _ => (q x (intervalGenerators_twist w (gen x hx))).integral) _

end External

namespace Sphere
def RigidReducedTraces : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 3 ≤ n → ∀ (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 3 ≤ Module.finrank ℂ V → ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ g ∈ twists (stabilizer w), Periodic ρ g) →
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) → ReducedTraces ρ

theorem configuration_iff_reduced :
    ConfigurationIntegrality ↔ RigidReducedTraces := by
  rw [configuration_iff_interval_traces]
  constructor
  · intro h I n hn w V _ _ _ ρ d irr det p r
    exact (interval_traces_iff_reduced ρ (fun g hg => (p g hg).quasiUnipotent)).mp
      (h hn w ρ d irr det p r)
  intro h I n hn w V _ _ _ ρ d irr det p r
  exact (interval_traces_iff_reduced ρ (fun g hg => (p g hg).quasiUnipotent)).mpr
    (h hn w ρ d irr det p r)

end Sphere
end CatLib.Frobenius
