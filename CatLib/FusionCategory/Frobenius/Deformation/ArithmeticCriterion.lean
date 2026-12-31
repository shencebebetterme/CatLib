/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:09:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.FixedSystems

/-! # An arithmetic criterion for stable tests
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

/-- At every odd coefficient prime one can move the system, preserving
any prescribed residual quotient, with finite fixed systems. -/
def Enough (C : Criterion G) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 < ℓ → ∀ κ : ℂ ≃+* PadicAlgCl ℓ,
    ∀ (F : Type) [Group F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (q : completion G →ₜ* F) (n : ℕ), ∃ p : ℕ, p.Prime ∧ ℓ ≠ p ∧ n < p ∧
      ∃ σ : completion G →ₜ* completion G, Motion C κ p σ ∧ FixedFinite ℓ p σ.toMonoidHom ∧
        ∀ x, q (σ x) = q x

variable [Group.FG G] {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

theorem Enough.nonzero [Nontrivial V] (e : Enough C) (s : ρ.IsSemisimpleRepresentation) :
    C.ok ρ := by
  by_contra f
  obtain ⟨D,_,_,b,o,R,_,_,_,_,_,ℓ,_,_,B,h,k⟩ := Criterion.deform s f
  obtain ⟨κ⟩ := padic_iso ℓ
  obtain ⟨P,a,v⟩ := extend_adic B
  have t : P.comp (incl G) = B := MonoidHom.ext v
  rw [← t] at k
  let F := (Matrix D D (ResidueField R))ˣ
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  let q : completion G →ₜ* F := ⟨reductionHom P,a.residual_continuous⟩
  obtain ⟨p,d,u,m,σ,y,z,r⟩ := e ℓ h κ F q (Nat.card F)
  exact k.obstruction a y ⟨d,u,m⟩ r z

theorem Enough.all (e : Enough C) (s : ρ.IsSemisimpleRepresentation) : C.ok ρ := by
  cases subsingleton_or_nontrivial V with
  | inr => exact e.nonzero s
  | inl =>
    let π : Representation ℂ G ℂ := 1
    have a : π.IsSemisimpleRepresentation := RepresentationTheory.semisimple_of_finite_image π
      ((finite_singleton 1).subset (range_subset_iff.mpr fun _ => rfl))
    exact C.project (π := π)
      ⟨0,0,fun _ => Subsingleton.elim _ _,fun _ _ => by simp,fun _ _ => Subsingleton.elim _ _⟩
      (e.nonzero a)

end CatLib.Frobenius.Deformation
