/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:14:44 +08:00
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index

/-! # Surjections whose fibers are the orbits of a group action

The target of such a map can be used directly in place of the orbit
quotient. An element of the source identifies its fiber with a coset space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open MulAction

/-- A surjection that identifies exactly the elements in the same orbit. -/
structure IsOrbitProjection (G : Type*) [Group G] {X Y : Type*} [MulAction G X] (f : X → Y) : Prop where
  surjective : Function.Surjective f
  eq_iff : ∀ x y, f x = f y ↔ ∃ g : G, g • x = y

namespace IsOrbitProjection
variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] {f : X → Y}
  (p : IsOrbitProjection G f)

/-- The induced bijection sends the orbit of an element to its image. -/
def orbitsEquiv : orbitRel.Quotient G X ≃ Y :=
  (Quotient.congrRight (r := orbitRel G X) (r' := Setoid.ker f)
    (fun x y => (p.eq_iff y x).symm.trans eq_comm)).trans
    (Setoid.quotientKerEquivOfSurjective _ p.surjective)

@[simp] theorem orbitsEquiv_mk (x : X) :
    p.orbitsEquiv (Quotient.mk _ x) = f x := rfl

include p in
theorem map_smul (g : G) (x : X) : f (g • x) = f x :=
  ((p.eq_iff x _).mpr ⟨g,rfl⟩).symm

include p in
theorem injective_iff : Function.Injective f ↔ ∀ x : X, ∀ g : G, g • x = x := by
  constructor
  · exact fun inj x g => inj (p.map_smul g x)
  · intro h x y e
    obtain ⟨g,rfl⟩ := (p.eq_iff x y).mp e
    exact (h x g).symm

section
variable (x : X)

def fiberEquivOrbit : {y // f y = f x} ≃ orbit G x :=
  Equiv.subtypeEquivRight fun y => eq_comm.trans (p.eq_iff x y)

@[simp] theorem fiberEquivOrbit_val (y : {y // f y = f x}) :
    (p.fiberEquivOrbit x y).val = y.val := rfl

def fiberEquivCosets : {y // f y = f x} ≃ G ⧸ stabilizer G x :=
  (p.fiberEquivOrbit x).trans (orbitEquivQuotientStabilizer _ x)

include p

theorem card_fiber_eq_index :
    Nat.card {y // f y = f x} = (stabilizer G x).index :=
  (Nat.card_congr (p.fiberEquivCosets x)).trans (Subgroup.index_eq_card _).symm

theorem card_fiber_mul_card_stabilizer :
    Nat.card {y // f y = f x} * Nat.card (stabilizer G x) = Nat.card G := by
  rw [p.card_fiber_eq_index,Subgroup.index_mul_card]

end

include p

section
variable {U V : Type*} [MulAction G U] {q : U → V} (r : IsOrbitProjection G q)
  (d : X → U) (hd : ∀ g : G, ∀ x, d (g • x) = g • d x)

include r hd

/-- An equivariant map sends each fiber onto the corresponding fiber,
even if it fails to be surjective globally. -/
theorem maps_fiber_onto (x : X) :
    Set.image d {a | f a = f x} = {b | q b = q (d x)} := by
  ext b
  constructor
  · rintro ⟨a,e,rfl⟩
    obtain ⟨g,rfl⟩ := (p.eq_iff x a).mp (Eq.symm e)
    change q (d (g • x)) = q (d x)
    rw [hd,r.map_smul]
  · intro e
    obtain ⟨g,rfl⟩ := (r.eq_iff (d x) b).mp (Eq.symm e)
    exact ⟨g • x,p.map_smul g x,hd g x⟩

/-- The relative index of stabilizers measures the change in the fiber
size when additional structure is forgotten equivariantly. -/
theorem card_fiber_eq_relIndex_mul (x : X) :
    Nat.card {a // f a = f x} =
      (stabilizer G x).relIndex (stabilizer G (d x)) *
        Nat.card {b // q b = q (d x)} := by
  rw [p.card_fiber_eq_index,r.card_fiber_eq_index]
  refine (Subgroup.relIndex_mul_index ?_).symm
  intro g e
  exact (hd g x).symm.trans (congrArg d (mem_stabilizer_iff.mp e))

end

theorem finite_fiber [Finite G] (z : Y) : Finite {y // f y = z} := by
  obtain ⟨x,rfl⟩ := p.surjective z
  exact Finite.of_equiv _ (p.fiberEquivCosets x).symm

theorem card_fiber_dvd (z : Y) : Nat.card {y // f y = z} ∣ Nat.card G := by
  obtain ⟨x,rfl⟩ := p.surjective z
  exact ⟨_,(p.card_fiber_mul_card_stabilizer x).symm⟩

theorem finite_iff [Finite G] : Finite X ↔ Finite Y := by
  constructor
  · intro _
    exact Finite.of_surjective _ p.surjective
  · intro _
    let _ := Finite.of_equiv _ p.orbitsEquiv.symm
    exact Finite.of_finite_mulAction_orbitRel_quotient G _

/-- Burnside's formula expressed using the given target. -/
theorem sum_fixed [Fintype G] [Finite X] :
    Nat.card Y * Nat.card G = ∑ g : G, Nat.card (fixedBy X g) := by
  classical
  let _ := Fintype.ofFinite X
  rw [← Nat.card_congr p.orbitsEquiv]
  simp only [Nat.card_eq_fintype_card,sum_card_fixedBy_eq_card_orbits_mul_card_group]

end IsOrbitProjection
end CatLib
