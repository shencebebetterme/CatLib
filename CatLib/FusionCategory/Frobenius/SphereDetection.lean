/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:11:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerQuotientWeights
public import CatLib.FusionCategory.Frobenius.SimpleAdjoint
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # A punctured sphere detects rigidity

If a surjective test sphere has the ordinary weight bound, every
nonzero deformation of the quotient would supply a middle-weight
eigenvector. This only uses a map from the test sphere to the
quotient. A lift of that map to the open group is unnecessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A B Q U V K : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  {D : Set B} {q r : ℕ}

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q]

namespace NormalInclusion

variable (N : NormalInclusion j) {a : A}

theorem Below.lift {μ : Representation ℂ A V} {c : PlaceContinuous κ μ} {R : ℝ}
    (h : N.Below c a R) (b : B) : N.Below c (j b * a) R := by
  intro l x e
  rw [map_mul,N.h1_trivial c,one_mul] at e
  exact h e

end NormalInclusion

namespace FrobeniusMap

variable (F : FrobeniusMap j k s t)

theorem bound_descends [FiniteDimensional ℂ V] (c : PlaceContinuous κ ρ) (a : A)
    [FiniteDimensional ℂ (adicH1 κ (pull ρ k))]
    [FiniteDimensional ℂ (adicH1 κ (pull (pull ρ t) j))]
    (h : ∀ z ∈ F.source.firstRoots (F.cont c) a, (q : ℝ) * ‖z‖^2 ≤ 1) :
    ∀ z ∈ F.target.firstRoots c (t a), (q : ℝ) * ‖z‖^2 ≤ 1 := by
  intro z m
  unfold NormalInclusion.firstRoots at m
  rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly] at m
  obtain ⟨x,hx⟩ := m.exists_hasEigenvector
  exact h z ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (eigenvalue_of_vector (F.transfer c a hx))))

variable {I : Type} [Finite I] {p ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}
    (S : SpherePresentation I B p) [T2Space B] [FiniteDimensional ℂ V]
    (P : InvariantForm ρ)

include P in
theorem rigid_of_below (hp : ℓ.Coprime p) (hr : 0 < r) (hq : 0 < q)
    (c : PlaceContinuous ι.toRingHom ρ) (a : A)
    (f : F.source.Peripheral a S.punctures q)
    (kill : ∀ x ∈ S.punctures, s (x^r) = 1)
    [FiniteDimensional ℂ (adicH1 ι.toRingHom (pull (pull ρ t) j))]
    (bound : ∀ z ∈ F.source.firstRoots (F.cont c) a, (q : ℝ) * ‖z‖^2 ≤ 1)
    (h : F.target.Below c (t a) (middleRadius q)) :
    ContinuousRigid ι.toRingHom (pull ρ k) := by
  have := Module.Finite.of_injective _ (F.injective ρ ι.toRingHom)
  rw [continuousRigid_iff]
  by_contra ne
  have : Nontrivial (adicH1 ι.toRingHom (pull ρ k)) := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨l,e⟩ := End.exists_eigenvalue ((F.target.coefficients ρ).h1
    (κ := ι.toRingHom) (c.comp F.target.continuous) (t a))
  obtain ⟨x,hx⟩ := e.exists_hasEigenvector
  have m := F.source.parabolic_weight S (P.pullForm t) hp hr hq (F.cont c)
    f (F.trivial kill ρ) bound (F.parabolic kill x) (F.transfer c a hx)
  exact (h hx).ne m

end FrobeniusMap

end CatLib.Frobenius.External.Companion
