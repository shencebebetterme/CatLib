/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:51:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberInduction

/-! # Independence of the chosen lift of Frobenius -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module
set_option backward.isDefEq.respectTransparency false

variable {A B V W K L : Type} [Group A] [TopologicalSpace A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [T2Space A] [IsTopologicalGroup A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [NormedField K] [NormedField L] {κ : ℂ →+* K} {ι : ℂ →+* L}
  {j : B →* A} {ρ : Representation ℂ A V} {τ : Representation ℂ A W}

namespace NormalInclusion
variable {N : NormalInclusion j} {D : Set (A × ℕ)} {R : ℝ} {a : A}

omit [FiniteDimensional ℂ V] in
theorem h1_trivial (N : NormalInclusion j) (c : PlaceContinuous κ ρ) (b : B) :
    (N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) (j b) = 1 :=
  LinearMap.ext (N.inner_trivial _ b)

omit [FiniteDimensional ℂ V] in
theorem first_lift (N : NormalInclusion j) (c : PlaceContinuous κ ρ)
    [FiniteDimensional ℂ (adicH1 κ (pull ρ j))] (b : B) (x : A) :
    N.firstRoots c (j b * x) = N.firstRoots c x := by
  unfold firstRoots
  rw [map_mul,N.h1_trivial c,one_mul]

theorem invariant_lift (N : NormalInclusion j) (ρ : Representation ℂ A V) (b : B) (x : A) :
    N.invariantRoots ρ (j b * x) = N.invariantRoots ρ x := by
  unfold invariantRoots
  rw [map_mul,N.h0_trivial,one_mul]

theorem ComparesInvariants.lift (h : N.ComparesInvariants κ ι D a R) (b : B) :
    N.ComparesInvariants κ ι D (j b * a) R := by
  intro V W _ _ _ _ _ _ ρ τ c d u v t
  rw [N.invariant_lift,N.invariant_lift]
  exact h c d u v t

theorem ComparesFirst.lift (h : N.ComparesFirst κ ι D a R) (b : B) :
    N.ComparesFirst κ ι D (j b * a) R := by
  intro V W _ _ _ _ _ _ ρ τ c d x y u v t
  obtain ⟨e,f,k⟩ := h c d x y u v t
  refine ⟨e,f,?_⟩
  rw [N.first_lift,N.first_lift,k]

end NormalInclusion

end CatLib.Frobenius.External.Companion
