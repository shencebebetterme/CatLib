/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:07:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Normalize

/-! # Transporting a failure by a continuous endomorphism
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
open IsLocalRing External.Companion Filter Topology
variable {H : Type} [Group H] [TopologicalSpace H] [IsLocalRing R] {L : MRep H D R}
    {B : MRep G D R}
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {φ : TestPoint R ℓ}
variable {p : ℕ}
open External.Companion.Weights
variable {C : Criterion G} {σ : completion G →ₜ* completion G}
    {P : MRep (completion G) D R}

/-- The test descends along the operator and holds on its fixed systems. -/
structure Motion (C : Criterion G) (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ)
    (σ : completion G →ₜ* completion G) : Prop where
  reflect : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A : Representation ℂ (completion G) V}, PlaceContinuous κ.toRingHom A →
    C.ok ((A.comp σ.toMonoidHom).comp (incl G)) → C.ok (A.comp (incl G))
  fixed : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A : Representation ℂ (completion G) V}, PlaceContinuous κ.toRingHom A →
    Avoids κ p A → Representation.IsSemisimpleRepresentation (A.comp (incl G)) →
    ∀ U : End ℂ V, IsUnit U → (∀ g, U * A g = A (σ g) * U) → C.ok (A.comp (incl G))

variable [Group.FG G] {Y : MRep G D R} {U : Matrix D D R}

theorem Failure.moved (h : Failure C b o ℓ (P.comp (incl G))) (a : Adic P)
    (t : Motion C κ p σ) (v : Based b o Y)
    (i : Intertwines ((P.comp σ.toMonoidHom).comp (incl G)) Y U)
    (r : scalar (residue R) (P.comp (incl G)) = scalar (residue R) Y) (φ : TestPoint R ℓ) :
    C.Bad b o (φ.complex κ ∘ encode Y) := by
  have u := unit_transfer (congrArg encode r)
    (show IsUnit (atPoint (encode (P.comp (incl G))) (discriminant b)) from by
      rw [eval_discriminant]; exact h.unitDisc)
  change IsUnit (atPoint (encode Y) (discriminant b)) at u
  rw [eval_discriminant] at u
  rw [← encode_scalar,C.bad_iff (v.scalar _)]
  refine ⟨(v.scalar _).linear.gram_unit.mp ?_,fun k => ?_⟩
  · rw [matrices_linear]
    exact scalar_unit u _
  apply (h.point κ φ).2
  apply t.reflect (a.place κ φ)
  exact C.project (i.map (φ.complex κ)).summand k

variable [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
    [IsAdicComplete (maximalIdeal R) R]

theorem Failure.no_fixed (h : Failure C b o ℓ (P.comp (incl G))) (a : Adic P)
    (t : Motion C κ p σ) (w : Excluded D R ℓ p)
    (i : Intertwines ((P.comp σ.toMonoidHom).comp (incl G)) Y U) (φ : TestPoint R ℓ) :
    φ.complex κ ∘ encode (P.comp (incl G)) ≠ φ.complex κ ∘ encode Y := by
  intro k
  rw [← encode_scalar,← encode_scalar] at k
  have z := i.map (φ.complex κ)
  rw [← encode_injective k] at z
  obtain ⟨M,u,e⟩ := z.linear_map
  have c := a.place κ φ
  obtain ⟨s,f⟩ := h.point κ φ
  apply f
  apply t.fixed c (a.avoids w κ φ) s M u
  exact (c.map (LinearMap.mulLeft ℂ M)).dense_ext
    ((c.comp σ.continuous).map (LinearMap.mulRight ℂ M)) (incl_dense G) e

end CatLib.Frobenius.Deformation
