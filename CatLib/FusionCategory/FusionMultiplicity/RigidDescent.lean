/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:45:30 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.VacuumCriterion
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Descent of rigidity along a local homomorphism

For a fixed associator, the vacuum test makes the rigid forms over two
coefficient rings correspond bijectively whenever the coefficient map
reflects units. The map need not be injective or surjective. This treats
residue maps and field extensions with the same construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory
universe z
variable {I : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M}

namespace RigidForm
variable {R S : Type z} [CommRing R] [CommRing S] (f : R →+* S) [IsLocalHom f]

/-- A rigid form is determined by its associator and duality on labels. -/
theorem ext {P Q : N.RigidForm R} (h : P.data = Q.data) (e : P.dual = Q.dual) : P = Q := by
  cases P
  cases Q
  congr

/-- Descend the duality on labels to the chosen lift of the associator. -/
def descend (D : N.RigidForm S) (A : N.Recoupling R) (h : A.map f = D.data) :
    N.RigidForm R :=
  A.rigidFormOfUnit D.dual D.invol D.uniqueVac fun a => by
    apply (isUnit_map_iff f _).mp
    have u := D.invertible a
    rw [← h] at u
    exact u

@[simp] theorem map_descend (D : N.RigidForm S) (A : N.Recoupling R) (h : A.map f = D.data) :
    (D.descend f A h).map f = D :=
  ext h rfl

/-- Rigid forms on a fixed associator correspond to rigid forms after
base change. Both directions preserve the duality on labels. -/
def fiberEquiv (A : N.Recoupling R) :
    {D : N.RigidForm R // D.data = A} ≃ {D : N.RigidForm S // D.data = A.map f} where
  toFun D := ⟨D.val.map f, congrArg (fun X => X.map f) D.property⟩
  invFun D := ⟨D.val.descend f A D.property.symm, rfl⟩
  left_inv D := Subtype.ext (ext D.property.symm rfl)
  right_inv D := Subtype.ext (D.val.map_descend f A D.property.symm)

end RigidForm

namespace Recoupling
variable {K k : Type z} [Field K] [Field k] (f : K →+* k) (D : N.Recoupling K)

/-- The duality equations for a fixed involution descend along a field
embedding once the category over the larger field is rigid. -/
def rigidFormOfExtension [RigidCategory (D.map f).Space] (d : I → I)
    (hd : Function.Involutive d)
    (hv : ∀ a i, N.allows (d a) a N.unit i = decide (i = N.unitSlot)) :
    N.RigidForm K :=
  ((D.map f).rigidForm d hd hv).descend f D rfl

/-- Over fields with the same prescribed vacuum channels, extension of
scalars preserves and reflects rigidity of the recoupling category. -/
theorem nonempty_rigid_map_iff (d : I → I) (hd : Function.Involutive d)
    (hv : ∀ a i, N.allows (d a) a N.unit i = decide (i = N.unitSlot)) :
    Nonempty (RigidCategory (D.map f).Space) ↔ Nonempty (RigidCategory D.Space) := by
  rw [(D.map f).nonempty_rigid_iff_vacuum_unit d hd hv,
    D.nonempty_rigid_iff_vacuum_unit d hd hv]
  exact forall_congr' fun a => isUnit_map_iff f _

end Recoupling
end CatLib.FusionMultiplicity.Rules
