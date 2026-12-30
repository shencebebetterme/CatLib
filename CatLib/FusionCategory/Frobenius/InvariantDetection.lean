/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:18:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricCosets
public import CatLib.FusionCategory.Frobenius.PointSpectra
public import CatLib.FusionCategory.Frobenius.FrobeniusMap

/-! # Detecting the space of invariants on a finite quotient

A subgroup meeting the chosen cosets has exactly the same fixed
space. This suffices for comparing characteristic polynomials on
invariants, even for groups with no single surjective test curve.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set Module LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A B U G V K : Type} [Group A] [Group B] [Group U] [Group G]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [NormedField K] {κ : ℂ →+* K}
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B] [IsTopologicalGroup B]
    {α : Representation ℂ B V} {ρ : Representation ℂ A V}

theorem invariants_mod (c : PlaceContinuous κ α) :
    ∃ N : OpenNormalSubgroup B, ∀ {G : Type} [Group G] (s : G →* B), FullMod N s →
      (pull α s).invariants = α.invariants := by
  let f := fun b => α b - 1
  obtain ⟨N,h⟩ := span_mod (c.sub (.const 1))
  refine ⟨N,fun {G} _ s m => ?_⟩
  ext v
  refine ⟨fun hv b => ?_,fun hv g => hv (s g)⟩
  have le : Submodule.span ℂ (range f) ≤ LinearMap.ker (applyₗ v) := by
    rw [show Submodule.span ℂ (range f) = _ from (h s m).symm]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact sub_eq_zero.mpr (hv g)
  exact sub_eq_zero.mp (show (α b - 1) v = 0 from le (Submodule.subset_span (mem_range_self b)))

variable [T2Space A] [IsTopologicalGroup A] [T2Space U] [IsTopologicalGroup U]
    [TopologicalSpace G] [CompactSpace G]
    {j : B →* A} {l : G →* U}

omit [T2Space B] [TotallyDisconnectedSpace B] [IsTopologicalGroup B] in
theorem NormalInclusion.invariant_of_fixed
    (N : NormalInclusion j) (L : NormalInclusion l)
    (f : U →* A) (ρ : Representation ℂ A V) (a : U)
    (eq : (pull (pull ρ f) l).invariants = (pull ρ j).invariants) :
    L.invariantRoots (pull ρ f) a = N.invariantRoots ρ (f a) := by
  let e := LinearEquiv.ofEq _ _ eq
  have he : e.conj ((L.coefficients (pull ρ f)).h0 a) =
      (N.coefficients ρ).h0 (f a) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  unfold NormalInclusion.invariantRoots
  rw [← he,e.charpoly_conj]

theorem NormalInclusion.invariant_mod (N : NormalInclusion j)
    (c : PlaceContinuous κ ρ) :
    ∃ M : OpenNormalSubgroup B,
      ∀ {H T Z : Type} [Group H] [Group T] [Group Z] [TopologicalSpace H] [TopologicalSpace T]
        [CompactSpace H]
        [T2Space T] [IsTopologicalGroup T] {i : H →* T} (L : NormalInclusion i)
        (f : T →* A) (a : T) (b : A) (s : Z →* B) (t : Z →* H),
        Function.Surjective t → (∀ x, f (i (t x)) = j (s x)) → FullMod M s → (∃ x, f a = j x * b) →
        L.invariantRoots (pull ρ f) a = N.invariantRoots ρ b := by
  obtain ⟨M,h⟩ := invariants_mod (α := pull ρ j) (c.comp N.continuous)
  refine ⟨M,?_⟩
  rintro H T Z _ _ _ _ _ _ _ _ i L f a b s t onto comm full ⟨x,e⟩
  have u : (pull (pull ρ f) i).invariants = (pull ρ j).invariants := by
    rw [← h s full]
    ext y
    constructor
    · intro m x
      change ρ (j (s x)) y = y
      rw [← comm]
      exact m (t x)
    intro m x
    obtain ⟨x,rfl⟩ := onto x
    change ρ (f (i (t x))) y = y
    rw [comm]
    exact m x
  rw [N.invariant_of_fixed L f ρ a u]
  unfold NormalInclusion.invariantRoots
  rw [e,map_mul,N.h0_trivial,one_mul]

end CatLib.Frobenius.External.Companion
