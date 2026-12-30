/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:13:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointSpectra

/-! # Rigidity transfer across a power quotient

Compare the ordinary cohomology on the open groups. Rigidity of the
source rules out leading roots there, since all nonzero residues have
strictly smaller weight. Descend this exclusion to the target quotient.
An independent sphere test can then detect all possible deformations.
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
variable [T2Space Q] [FiniteDimensional ℂ V] {ℓ m : ℕ}
  [Fact ℓ.Prime] [Fact m.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ} {μ : ℂ ≃+* PadicAlgCl m}
  {X : Set U} {E : Set (A × ℕ)} {τ : Representation ℂ U V}

namespace FrobeniusMap

variable (F : FrobeniusMap j k s t)

omit [T2Space A] [IsTopologicalGroup A] [CompactSpace B] [T2Space U]
  [IsTopologicalGroup U] [CompactSpace Q] [T2Space Q] in
include F in
theorem projections (h : PureSimple k X ι ρ) :
    InvariantProjections (pull (pull (ρ.linHom ρ) t) j) := by
  rw [F.agrees,← pull_linHom,← pull_linHom]
  apply adjoint_projections
  have e := irreducible_pull_dense (κ := ι.toRingHom) (σ := pull ρ k)
    (h.cont.comp F.target.continuous) F.surj.denseRange h.irr
  infer_instance

omit [T2Space A] [IsTopologicalGroup A] [CompactSpace B] [T2Space U]
  [IsTopologicalGroup U] [CompactSpace Q] [T2Space Q] [TopologicalSpace A] [TopologicalSpace Q] in
theorem pure (pts : ∀ x d, (x,d) ∈ E → (t x)⁻¹ ∈ X) (h : PureSimple k X ι ρ) :
    PureOver E (pull (ρ.linHom ρ) t) := by
  intro x d m
  have e := (h.pure _ (pts x d m)).inv
  rw [inv_inv] at e
  exact e.adjoint

/-- No middle-weight eigenvalue on the power quotient of the target. -/
theorem exclude_middle_of_pure (a : A) (h : PowerKernel s D r) (hq : 1 < q)
    (pts : ∀ x d, (x,d) ∈ E → (t x)⁻¹ ∈ X)
    (per : ∀ x ∈ D, ∃ b, F.source.action a x = b*x^q*b⁻¹ ∧ PureAt ρ (t ((j b)⁻¹*a))⁻¹)
    (independence : F.source.ComparesFirst ι.toRingHom μ.toRingHom E a (middleRadius q))
    (c : PureSimple k X ι ρ) (d : PureSimple k X μ τ)
    (eq : ∀ x ∈ X, (ρ x).charpoly = (τ x).charpoly)
    (rigid : RigidOn k ι ρ) :
    F.target.Below d.cont.linHom (t a) (middleRadius q) := by
  have poly : MatchingAt E (pull (ρ.linHom ρ) t) (pull (τ.linHom τ) t) := by
    intro x n m
    have e := inverse_of_charpoly (eq _ (pts x n m))
    rw [inv_inv] at e
    exact adjoint_match e
  have same := independence (F.cont c.cont.linHom) (F.cont d.cont.linHom)
    (F.projections c) (F.projections d) (pure pts c) (pure pts d) poly
  apply F.below_descends
  apply NormalInclusion.SameFirst.below F.source same
  apply F.below_of_rigid h c.cont.linHom hq a
  · intro x m
    obtain ⟨b,hb,u⟩ := per x m
    have e := u.inv
    rw [inv_inv] at e
    exact ⟨b,hb,e.adjoint⟩
  rw [RigidOn,pull_linHom] at rigid
  exact rigid

/-- In particular the boundary tests can be ordinary point tests. -/
theorem exclude_middle (a : A) (h : PowerKernel s D r) (hq : 1 < q)
    (pts : ∀ x d, (x,d) ∈ E → (t x)⁻¹ ∈ X)
    (per : ∀ x ∈ D, ∃ b, F.source.action a x = b*x^q*b⁻¹ ∧ (t ((j b)⁻¹*a))⁻¹ ∈ X)
    (independence : F.source.ComparesFirst ι.toRingHom μ.toRingHom E a (middleRadius q))
    (c : PureSimple k X ι ρ) (d : PureSimple k X μ τ)
    (eq : ∀ x ∈ X, (ρ x).charpoly = (τ x).charpoly)
    (rigid : RigidOn k ι ρ) :
    F.target.Below d.cont.linHom (t a) (middleRadius q) := by
  refine F.exclude_middle_of_pure a h hq pts ?_ independence c d eq rigid
  intro x hx
  obtain ⟨b,e,m⟩ := per x hx
  exact ⟨b,e,c.pure _ m⟩

end FrobeniusMap

end CatLib.Frobenius.External.Companion
