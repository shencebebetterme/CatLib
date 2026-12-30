/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:57:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineNormalization
public import Mathlib.Topology.Algebra.Group.Quotient

/-! # The arithmetic group of a principal open

Use the generic Galois group modulo inertia at all geometric points
where the defining function is nonzero. The construction also works
within a chosen normal extension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- A normal integral extension with its profinite group of symmetries.
The canonical instance uses the whole separable closure. -/
structure NormalExtension (R : Type) [CommRing R] where
  S : Type
  G : Type
  [ring : CommRing S]
  [alg : Algebra R S]
  [int : Algebra.IsIntegral R S]
  [domain : IsDomain S]
  [group : Group G]
  [top : TopologicalSpace G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [td : TotallyDisconnectedSpace G]
  [topGroup : IsTopologicalGroup G]
  [act : MulSemiringAction G S]
  injective : Function.Injective (algebraMap R S)
  base : ∀ (g : G) (x : R), g • algebraMap R S x = algebraMap R S x
  locally : ∀ s : S, IsLocallyConstant fun g : G => g • s
  invariant : ∀ s : S, (∀ g : G, g • s = s) → ∃ x, algebraMap R S x = s

namespace NormalExtension

attribute [instance] ring alg int domain group top compact t2 td topGroup act

def generic (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] : NormalExtension R where
  S := LiftRing R
  G := Deck R
  injective := lift_injective R
  base := deck_base
  locally := deck_locally_constant
  invariant := deck_invariant

variable {R F A : Type} [CommRing R] [Field F] [Group A] (P : NormalExtension R)

theorem extend_point [IsAlgClosed F] (x : R →+* F) :
    ∃ y : P.S →+* F, ∀ r, y (algebraMap R _ r) = x r :=
  extend_to_integral P.injective x

theorem transitive (x y : P.S →+* F)
    (e : ∀ a, x (algebraMap R _ a) = y (algebraMap R _ a)) :
    ∃ g : P.G, ∀ s, y (g • s) = x s := by
  apply conjugate_lifts P.locally x y
  intro s hs
  obtain ⟨z,rfl⟩ := P.invariant s hs
  exact e z

/-- Inertia as the stabilizer of a field-valued point upstairs. -/
def inertia (D : R) : Set P.G :=
  {g | ∃ (F : Type) (_ : Field F) (y : P.S →+* F),
    y (algebraMap R _ D) ≠ 0 ∧ ∀ s, y (g • s) = y s}

def Unramified (D : R) (π : P.G →* A) : Prop := ∀ g ∈ P.inertia D, π g = 1

def relations (D : R) : Subgroup P.G :=
  (Subgroup.normalClosure (P.inertia D)).topologicalClosure

instance (D : R) : (P.relations D).Normal :=
  (Subgroup.normalClosure (P.inertia D)).is_normal_topologicalClosure

instance (D : R) : IsClosed (P.relations D : Set P.G) := isClosed_closure

abbrev Fundamental (D : R) := P.G ⧸ P.relations D

def project (D : R) : P.G →* P.Fundamental D := QuotientGroup.mk' _

theorem unramified (D : R) : P.Unramified D (P.project D) :=
  fun _ h => (QuotientGroup.eq_one_iff _).mpr
    ((Subgroup.normalClosure (P.inertia D)).le_topologicalClosure (Subgroup.subset_normalClosure h))

theorem continuous_project (D : R) : Continuous (P.project D) := QuotientGroup.continuous_mk

theorem surjective_project (D : R) : Function.Surjective (P.project D) :=
  QuotientGroup.mk'_surjective _

variable {P} {π : P.G →* A} {D : R}

theorem Unramified.factor [TopologicalSpace A] [T2Space A] (h : P.Unramified D π)
    (c : Continuous π) :
    ∃ f : P.Fundamental D →* A, Continuous f ∧ ∀ g, f (P.project D g) = π g := by
  have sub : P.relations D ≤ π.ker := Subgroup.topologicalClosure_minimal _
    (Subgroup.normalClosure_le_normal h) (isClosed_singleton.preimage c : IsClosed (π ⁻¹' {1}))
  refine ⟨QuotientGroup.lift _ π sub,?_,fun _ => rfl⟩
  have u := P.continuous_project D
  exact (u.isClosedMap.isQuotientMap u (P.surjective_project D)).continuous_iff.mpr c

theorem Unramified.eq (h : P.Unramified D π) {y : P.S →+* F}
    (nz : y (algebraMap R _ D) ≠ 0) {a b : P.G}
    (e : ∀ s, y (a • s) = y (b • s)) : π a = π b := by
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul]
  exact h _ ⟨F,inferInstance,y,nz,fun s => by rw [mul_smul,e,smul_inv_smul]⟩

end NormalExtension

end CatLib.Frobenius.External.Companion.Affine
