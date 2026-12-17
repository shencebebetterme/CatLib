/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:56:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConnectedCharacter
public import CatLib.FusionCategory.Frobenius.RankTwoConfiguration
public import CatLib.FusionCategory.Frobenius.NormalRestriction

/-! # The positive interval test for integral monodromy

The span of the positive words is stable under inverse generators by
quasi-unipotence. It therefore suffices to test characters on positive
interval words with connected support. Words of length zero, one or
two are automatic.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open ArtinBraid ColoredBraid External Sphere Constituent Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Constituent
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)

theorem span_positive (s : Set G) (q : ∀ g ∈ s, QuasiUnipotent ρ g) (g : G)
    (hg : g ∈ Subgroup.closure s) :
    ρ g ∈ Submodule.span ℤ (ρ '' (Submonoid.closure s : Set G)) := by
  let N := Submodule.span ℤ (ρ '' (Submonoid.closure s : Set G))
  let F := Algebra.lmul ℂ (End ℂ V)
  let σ : Representation ℂ G (End ℂ V) := F.toMonoidHom.comp ρ
  have unip (x) (hx : x ∈ s) : QuasiUnipotent σ x := by
    obtain ⟨n,hn,h⟩ := q x hx
    refine ⟨n,hn,?_⟩
    have e := h.map F
    rw [map_sub,map_one] at e
    exact e
  have stab (x) (hx : x ∈ s) : ∀ A ∈ N, σ x A ∈ N := by
    change N ≤ N.comap ((σ x).restrictScalars ℤ)
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change ρ x * ρ y ∈ N
    rw [← map_mul]
    exact Submodule.subset_span ⟨x*y,Submonoid.mul_mem _ (Submonoid.subset_closure hx) hy,rfl⟩
  have one : (1 : End ℂ V) ∈ N := Submodule.subset_span ⟨1,Submonoid.one_mem _,map_one ρ⟩
  have he : ρ g * 1 ∈ N := stable_closure σ N stab unip g hg 1 one
  rwa [mul_one] at he

theorem integral_on_closure [FiniteDimensional ℂ V] {s : Set G}
    (q : ∀ g ∈ s, QuasiUnipotent ρ g)
    (h : ∀ l : List G, (∀ g ∈ l, g ∈ s) → IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod))) :
    IntegralCharacter (ρ.comp (Subgroup.closure s).subtype) := by
  let f := (LinearMap.trace ℂ V).restrictScalars ℤ
  have le : Submodule.span ℤ (ρ '' (Submonoid.closure s : Set G)) ≤
      (integralClosure ℤ ℂ).toSubmodule.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨l,hl,eq⟩ : ∃ l : List G, (∀ x ∈ l, x ∈ s) ∧ l.prod = g := by
      induction hg using Submonoid.closure_induction_left with
      | one => exact ⟨[],by simp,rfl⟩
      | mul_left x hx y _ ih =>
        obtain ⟨l,hl,rfl⟩ := ih
        exact ⟨x::l,by simpa only [List.forall_mem_cons] using And.intro hx hl,rfl⟩
    subst g
    exact h l hl
  exact fun g => le (span_positive ρ s q _ g.property)

end Constituent

namespace External
variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

def IntervalTraces : Prop :=
  ∀ l : List (stabilizer w), 3 ≤ l.length → ConnectedSupport l → (∀ g ∈ l, g ∈ intervalGenerators w) →
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod))

theorem interval_traces_iff (ss : ρ.IsSemisimpleRepresentation)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) :
    StableSpan ρ ↔ IntervalTraces ρ := by
  refine ⟨fun h l _ _ _ => h.character _,?_⟩
  intro h
  let p := (endpointPerm n).comp (stabilizer w).subtype
  have gen : p.ker = Subgroup.closure (intervalGenerators w) := intervalGenerators_kernel w
  have fg : Group.FG p.ker := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,gen.symm,intervalGenerators_finite w⟩)
  have sub := Boundary.normal_restriction ρ p.ker ss
  have ic : IntegralCharacter (ρ.comp p.ker.subtype) := by
    rw [gen]
    refine integral_on_closure ρ (fun g hg => q g (intervalGenerators_twist w hg)) ?_
    apply trace_of_connected
    intro l hl con
    rcases l with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
    · simp only [List.prod_nil,map_one,LinearMap.trace_one]
      exact isIntegral_natCast _
    · rw [List.prod_singleton]
      exact (q x (intervalGenerators_twist w (hl x (by simp)))).trace
    · rw [List.prod_cons,List.prod_singleton]
      exact (quasi_product q (intervalGenerators_pair w (hl x (by simp)) (hl y (by simp)))).trace
    · exact h _ (by simp) con hl
  obtain ⟨L,fin,full,stable⟩ := (stableSpan_iff_character _).mpr ic
  exact stableSpan_of_kernel ρ p L fin full (fun g hg => stable ⟨g,hg⟩)

theorem integralModel_iff_interval_traces (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) :
    IntegralModel ρ ↔ IntervalTraces ρ :=
  (integralModel_iff_stableSpan irr).trans (interval_traces_iff ρ inferInstance q)

end External
end CatLib.Frobenius

namespace CatLib.Frobenius.Sphere
open External ColoredBraid Constituent

/-- The remaining scalar arithmetic condition for Theorem 1.1. -/
def RigidIntervalTraces : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 3 ≤ n → ∀ (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 3 ≤ Module.finrank ℂ V → ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ g ∈ twists (stabilizer w), Periodic ρ g) →
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) → IntervalTraces ρ

theorem configuration_iff_interval_traces :
    ConfigurationIntegrality ↔ RigidIntervalTraces := by
  rw [configuration_iff_rank_three]
  constructor
  · intro h I n hn w V _ _ _ ρ d irr det p r l _ _ _
    exact (h hn w ρ d irr det p r).character _
  intro h I n hn w V _ _ _ ρ d irr det p r
  exact (interval_traces_iff ρ inferInstance (fun g hg => (p g hg).quasiUnipotent)).mpr
    (h hn w ρ d irr det p r)

end CatLib.Frobenius.Sphere
