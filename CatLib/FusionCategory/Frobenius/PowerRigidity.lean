/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:17:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OpenRigidity

/-! # A rigidity criterion from two geometric tests

The open group computes the middle-weight spectrum. A second test by a
punctured sphere detects geometric deformations. The two lifts of
Frobenius need only agree modulo the geometric subgroup of the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A B Q U V : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V]
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  {D : Set B} {q r : ℕ}

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q] [T2Space Q]
  [FiniteDimensional ℂ V] {ℓ m : ℕ} [Fact ℓ.Prime] [Fact m.Prime]
  {ι : ℂ ≃+* PadicAlgCl ℓ} {μ : ℂ ≃+* PadicAlgCl m}
  {X : Set U} {E : Set (A × ℕ)} {τ : Representation ℂ U V}
  {M H I : Type} [Group M] [TopologicalSpace M] [Group H] [TopologicalSpace H]
  [T2Space H] [IsTopologicalGroup H] [CompactSpace M] [T2Space M] [Finite I]
  {l : M →* H} {u : M →* Q} {v : H →* U} {p n : ℕ}

namespace FrobeniusMap

theorem rigidity_of_pure (F : FrobeniusMap j k s t) (G : FrobeniusMap l k u v)
    (S : SpherePresentation I M p) (hp : m.Coprime p)
    (a : A) (h : PowerKernel s D r) (hq : 1 < q)
    (pts : ∀ x d, (x,d) ∈ E → (t x)⁻¹ ∈ X)
    (per : ∀ x ∈ D, ∃ b, F.source.action a x = b*x^q*b⁻¹ ∧ PureAt ρ (t ((j b)⁻¹*a))⁻¹)
    (independence : F.source.ComparesFirst ι.toRingHom μ.toRingHom E a (middleRadius q))
    (z : H) (same : ∃ b, v z = k b * t a) (hn : 0 < n)
    (f : G.source.Peripheral z S.punctures q) (kill : ∀ x ∈ S.punctures, u (x^n) = 1)
    (c : PureSimple k X ι ρ) (d : PureSimple k X μ τ)
    (eq : ∀ x ∈ X, (ρ x).charpoly = (τ x).charpoly)
    (rigid : RigidOn k ι ρ)
    [FiniteDimensional ℂ (adicH1 μ.toRingHom (pull (pull (τ.linHom τ) v) l))]
    (bound : ∀ w ∈ G.source.firstRoots (G.cont d.cont.linHom) z, (q : ℝ) * ‖w‖^2 ≤ 1) :
    RigidOn k μ τ := by
  have b : F.target.Below d.cont.linHom (t a) (middleRadius q) :=
    F.exclude_middle_of_pure a h hq pts per independence c d eq rigid
  rw [RigidOn,pull_linHom]
  apply G.rigid_of_below S (traceForm τ) hp hn (Nat.zero_lt_of_lt hq) d.cont.linHom z f kill bound
  obtain ⟨g,hg⟩ := same
  rw [hg]
  exact NormalInclusion.Below.lift F.target (c := d.cont.linHom) b g

/-- The special case where boundary elements already occur in the
original point set. -/
theorem rigidity (F : FrobeniusMap j k s t) (G : FrobeniusMap l k u v)
    (S : SpherePresentation I M p) (hp : m.Coprime p)
    (a : A) (h : PowerKernel s D r) (hq : 1 < q)
    (pts : ∀ x d, (x,d) ∈ E → (t x)⁻¹ ∈ X)
    (per : ∀ x ∈ D, ∃ b, F.source.action a x = b*x^q*b⁻¹ ∧ (t ((j b)⁻¹*a))⁻¹ ∈ X)
    (independence : F.source.ComparesFirst ι.toRingHom μ.toRingHom E a (middleRadius q))
    (z : H) (same : ∃ b, v z = k b * t a) (hn : 0 < n)
    (f : G.source.Peripheral z S.punctures q) (kill : ∀ x ∈ S.punctures, u (x^n) = 1)
    (c : PureSimple k X ι ρ) (d : PureSimple k X μ τ)
    (eq : ∀ x ∈ X, (ρ x).charpoly = (τ x).charpoly)
    (rigid : RigidOn k ι ρ)
    [FiniteDimensional ℂ (adicH1 μ.toRingHom (pull (pull (τ.linHom τ) v) l))]
    (bound : ∀ w ∈ G.source.firstRoots (G.cont d.cont.linHom) z, (q : ℝ) * ‖w‖^2 ≤ 1) :
    RigidOn k μ τ := by
  refine F.rigidity_of_pure G S hp a h hq pts ?_ independence z same hn f kill c d eq rigid bound
  intro x hx
  obtain ⟨b,e,m⟩ := per x hx
  exact ⟨b,e,c.pure _ m⟩

end FrobeniusMap

end CatLib.Frobenius.External.Companion
