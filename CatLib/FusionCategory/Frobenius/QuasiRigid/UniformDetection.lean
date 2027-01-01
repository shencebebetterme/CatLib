/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:59:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalSpectrum
import CatLib.FusionCategory.Frobenius.FiniteRestriction

/-! # A finite test for injectivity on the entire first cohomology group

Use the span of the evaluation operators. A single detecting curve
can then be chosen before the eigenvectors are known.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {A B V K : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K} {p : ℕ}
  {j : B →* A} {ρ : Representation ℂ A V} {α : Representation ℂ B V}
  {D : Set B} {x y : B}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ (adicH1 κ α)]

namespace adicCocycles

/-- Finiteness of the cohomology group suffices. The geometric group
can have infinitely many topological generators. -/
theorem finite_of_first (c : PlaceContinuous κ α) : FiniteDimensional ℂ (adicCocycles κ α) := by
  obtain ⟨t,h⟩ := (mkClass κ α).exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  apply Module.Finite.of_surjective (t.coprod (delta c))
  intro z
  have e : mkClass κ α (t (mkClass κ α z)) = mkClass κ α z := DFunLike.congr_fun h _
  let y := t (mkClass κ α z)
  have u : z-y+y = z := ext fun g => sub_add_cancel (eval g z) (eval g y)
  have k : mkClass κ α (z-y) = 0 := by
    suffices mkClass κ α (z-y) + mkClass κ α y = 0 + mkClass κ α y from add_right_cancel this
    rw [← map_add,u,zero_add]
    exact e.symm
  obtain ⟨v,hv⟩ := (exact_class c _).mp k
  exact ⟨(mkClass κ α z,v),by rw [coprod_apply,hv,add_comm]; exact u⟩

variable [T2Space B] [IsTopologicalGroup B] [TotallyDisconnectedSpace B] [CompactSpace B]

private theorem detect_linear {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (E : B → U →ₗ[ℂ] V)
    (d : ∀ z, PlaceContinuous κ fun g => E g z) :
    ∃ N : OpenNormalSubgroup B, ∀ {G : Type} [Group G] (s : G →* B), FullMod N s →
      ∀ z : U, (∀ g, E (s g) z = 0) → ∀ x, E x z = 0 := by
  obtain ⟨N,h⟩ := span_mod (PlaceContinuous.operator (u := E) d)
  refine ⟨N,fun {G} _ s m z hz x => ?_⟩
  have inc : Submodule.span ℂ (Set.range E) ≤ LinearMap.ker (LinearMap.applyₗ z) := by
    rw [← h s m]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hz g
  exact inc (Submodule.subset_span (Set.mem_range_self x))

/-- Full image on one finite quotient detects every continuous cocycle.
This works for nontrivial coefficients and therefore also detects
when two primitives agree. -/
theorem detect_all (c : PlaceContinuous κ α) :
    ∃ N : OpenNormalSubgroup B, ∀ {G : Type} [Group G] (s : G →* B), FullMod N s →
      ∀ z : adicCocycles κ α, (∀ g, eval (s g) z = 0) → z = 0 := by
  have := finite_of_first c
  obtain ⟨N,h⟩ := detect_linear (κ := κ) (U := adicCocycles κ α) eval adicCocycles.continuous
  exact ⟨N,fun {G} _ s m z hz => ext fun x => (h s m z hz x).trans (map_zero _).symm⟩

theorem detect_classes (c : PlaceContinuous κ α) :
    ∃ N : OpenNormalSubgroup B, ∀ {G : Type} [Group G] (s : G →* B), FullMod N s →
      ∀ (z : adicCocycles κ α) (v : V), (∀ g, α (s g) v - v = eval (s g) z) →
        mkClass κ α z = 0 := by
  obtain ⟨N,h⟩ := detect_all c
  refine ⟨N,fun {G} _ s m z v e => (exact_class c z).mpr ⟨v,sub_eq_zero.mp ?_⟩⟩
  exact h s m _ fun g => by rw [map_sub,eval_delta,e,sub_self]

omit [T2Space B] [IsTopologicalGroup B] [TotallyDisconnectedSpace B] [CompactSpace B] in
/-- It is enough to hit one finite quotient of a fixed finite cover.
The image map need not be injective. -/
theorem detect_cover {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [TotallyDisconnectedSpace P] [CompactSpace P] {i : P →* B}
    (ci : Continuous i) (fi : i.range.FiniteIndex) (c : PlaceContinuous κ α) :
    ∃ N : OpenNormalSubgroup P, ∀ {G : Type} [Group G] (s : G →* P), FullMod N s →
      ∀ (z : adicCocycles κ α) (v : V), (∀ g, α (i (s g)) v - v = eval (i (s g)) z) →
        mkClass κ α z = 0 := by
  have := finite_of_first c
  obtain ⟨N,h⟩ := detect_linear (κ := κ) (U := adicCocycles κ α) (fun x => eval (i x))
    (fun z => (adicCocycles.continuous z).comp ci)
  refine ⟨N,fun {G} _ s m z v e => ?_⟩
  have l := h s m (delta c v - z) (fun g => sub_eq_zero.mpr (e g))
  apply Subtype.ext
  let F := QuotientGroup.mk' i.range.normalCore
  refine Boundary.finite_restriction (A := Rep.of α) z.val F ⟨v,?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨x,rfl⟩ := i.range.normalCore_le ((QuotientGroup.eq_one_iff _).mp (show F b = 1 from hb))
  exact sub_eq_zero.mp (l x)

end adicCocycles

end CatLib.Frobenius.External.Companion
