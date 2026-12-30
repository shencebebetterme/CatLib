/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:49:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointSpectra

/-! # Induction for the leading Frobenius roots in degree one

The fiber calculation is needed at every point of the base. It gives
pure coefficients in degree zero and mixed coefficients in degree one.
The first pair is compared by induction and the second by a single
geometrically surjective curve.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {M B Q A U V K : Type} [Group M] [Group B] [Group Q] [Group A] [Group U]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {j : B →* A} {k : Q →* U} {p : A →* U}
  {ρ : Representation ℂ A V}
variable [CompactSpace M] [T2Space A] [IsTopologicalGroup A]
variable [T2Space B] [IsTopologicalGroup B]
variable [CompactSpace Q] [CompactSpace A] [CompactSpace B] [T2Space U] [IsTopologicalGroup U]
  {L W : Type} [NormedField L] {ι : ℂ →+* L} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {τ : Representation ℂ A W}
  {D : Set (U × ℕ)} {R : ℝ} {a : A}

omit [CompactSpace A] [T2Space B] [IsTopologicalGroup B] in
/-- A test group with surjective geometric part detects the invariant comparison. -/
theorem NormalInclusion.compares_of_cover (N : NormalInclusion k) (P : NormalInclusion j)
    (f : A →* U) (c : Continuous f) (cover : (f.comp j).range = k.range)
    (h : P.ComparesInvariants κ ι {x | (f x.1,x.2) ∈ D} a R) :
    N.ComparesInvariants κ ι D (f a) R := by
  intro V W _ _ _ _ _ _ μ ν u v x y e
  have x' : BoundedOver {x : A × ℕ | (f x.1,x.2) ∈ D} (pull μ f) R :=
    fun b n m => x (f b) n m
  have y' : BoundedOver {x : A × ℕ | (f x.1,x.2) ∈ D} (pull ν f) R :=
    fun b n m => y (f b) n m
  rw [← N.invariant_pull P f cover μ a,← N.invariant_pull P f cover ν a]
  exact h (u.comp c) (v.comp c) x' y' (fun b n m => e (f b) n m)

namespace FiberSequence

variable (S : FiberSequence j k i q p)

theorem step
    (base : S.base.ComparesFirst κ ι D (p a) R)
    (test : S.base.ComparesInvariants κ ι D (p a) R)
    (c : PlaceContinuous κ ρ) (d : PlaceContinuous ι τ)
    (u : InvariantProjections (pull ρ j)) (v : InvariantProjections (pull τ j))
    [FiniteDimensional ℂ (adicCocycles κ (pull ρ (j.comp i)))]
    [FiniteDimensional ℂ (adicCocycles ι (pull τ (j.comp i)))]
    [FiniteDimensional ℂ (adicH1 κ (pull ρ (j.comp i)))]
    [FiniteDimensional ℂ (adicH1 ι (pull τ (j.comp i)))]
    (u₀ : PureOver D (S.directZero ρ)) (v₀ : PureOver D (S.directZero τ))
    (e₀ : MatchingAt D (S.directZero ρ) (S.directZero τ))
    (u₁ : BoundedOver D (S.directOne c) R) (v₁ : BoundedOver D (S.directOne d) R)
    (e₁ : MatchingAt D (S.directOne c) (S.directOne d)) : S.total.SameFirst c d a R := by
  have h : InvariantProjections (pull (S.directZero ρ) k) := by
    rw [S.pull_zero]
    exact S.geom.base_projections u
  have h' : InvariantProjections (pull (S.directZero τ) k) := by
    rw [S.pull_zero]
    exact S.geom.base_projections v
  have c' : PlaceContinuous κ (pull (S.directZero ρ) k) :=
    (S.continuous_zero c).comp S.base.continuous
  have d' : PlaceContinuous ι (pull (S.directZero τ) k) :=
    (S.continuous_zero d).comp S.base.continuous
  obtain ⟨w,w',e⟩ := base (S.continuous_zero c) (S.continuous_zero d) h h' u₀ v₀ e₀
  have f := test (S.continuous_one c) (S.continuous_one d) u₁ v₁ e₁
  have := S.finite_total c u
  have := S.finite_total d v
  refine ⟨inferInstance,inferInstance,?_⟩
  unfold NormalInclusion.firstRoots at e ⊢
  unfold NormalInclusion.invariantRoots at f
  rw [S.split_roots c u c',S.split_roots d v d',Multiset.filter_add,Multiset.filter_add,e,f]

end FiberSequence

end CatLib.Frobenius.External.Companion
