/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:59:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.StableTests

/-! # Deforming counterexamples with a fixed word basis

A failure of the test on any nonzero semisimple system yields an integral
family with semisimple counterexamples at all of its ℓ-adic points.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Axes Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
variable [Group.FG G] {B : MRep G D R}
variable {x : Indices G D → ℂ} {y : Indices G D → R}
open IsLocalRing
variable {C : Criterion G} {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

structure Failure (C : Criterion G) (b : D → G) (o : D) (ℓ : ℕ) [Fact ℓ.Prime]
    [IsLocalRing R] (B : MRep G D R) : Prop extends Based b o B where
  unitDisc : IsUnit (gram b B).det
  orbit : LocalOrbit ℓ (C.Bad b o) (encode B)

theorem Criterion.deform [Nontrivial V] (s : ρ.IsSemisimpleRepresentation) (h : ¬ C.ok ρ) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (b : D → G) (o : D)
      (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (_ : IsAdicComplete (maximalIdeal R) R) (_ : Finite (ResidueField R))
      (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : CharP (ResidueField R) ℓ) (B : MRep G D R),
        2 < ℓ ∧ Failure C b o ℓ B := by
  obtain ⟨D,_,b,o,A,u,v,p⟩ := framed_summand s
  let _ : DecidableEq D := Classical.typeDecidableEq _
  have bad : C.Bad b o (encode (matrices A)) := by
    rw [C.bad_iff v.based,linear_matrices]
    exact ⟨u,fun a => h (C.retract p a)⟩
  obtain ⟨R,_,_,_,_,_,ℓ,_,_,x,y,l,t,e,k,q⟩ :=
    (C.bad_stable b o).orbit bad (C.bad_disc (b := b) (o := o))
  obtain ⟨X,rfl,m,_⟩ := t
  let a := m.equations.specialize e
  refine ⟨D,inferInstance,inferInstance,b,o,R,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,ℓ,inferInstance,inferInstance,a.lift,l,a.based,?_,?_⟩
  · rw [← eval_discriminant,a.encode_lift]
    exact k
  rw [a.encode_lift]
  exact q

variable [IsLocalRing R]

theorem Failure.point (h : Failure C b o ℓ B) (κ : ℂ ≃+* PadicAlgCl ℓ) (φ : TestPoint R ℓ) :
    (linear (scalar (φ.complex κ) B)).IsSemisimpleRepresentation ∧
      ¬ C.ok (linear (scalar (φ.complex κ) B)) :=
  (C.bad_iff (h.toBased.scalar _)).mp (h.orbit.member κ φ)

end CatLib.Frobenius.Deformation
