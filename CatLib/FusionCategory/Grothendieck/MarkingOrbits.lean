/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:02:17 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkingAction
public import CatLib.GroupTheory.OrbitProjection

/-! # The orbit space and fibers of the forgetful map on markings

An unmarked tensor class is an orbit of marked classes. Each fiber has finite
size equal to the index of the permutations lifted by autoequivalences.
These assertions need no finiteness theorem for the set of tensor classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Realization
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u v w u' v'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
variable (k h)

open MulAction

theorem markingProjection :
    IsOrbitProjection t.automorphisms (forgetMarking.{u,v} k h) :=
  ⟨forgetMarking_surjective k h,forgetMarking_eq_iff k h⟩

/-- The orbit quotient identifies canonically with the tensor classes. -/
def orbitsEquivTensor :
    orbitRel.Quotient t.automorphisms (Quotient (markedSetoid.{u,v} k h)) ≃
      Quotient (tensorSetoid.{u,v} k h) :=
  (markingProjection k h).orbitsEquiv

@[simp] theorem orbitsEquivTensor_mk (x : Quotient (markedSetoid.{u,v} k h)) :
    orbitsEquivTensor k h (Quotient.mk _ x) = forgetMarking k h x := rfl

section
variable (x : Quotient (markedSetoid.{u,v} k h))

/-- The fiber at a marked representative is its orbit, with unchanged elements. -/
def fiberEquivOrbit :
    {y // forgetMarking k h y = forgetMarking k h x} ≃ orbit t.automorphisms x :=
  (markingProjection k h).fiberEquivOrbit x

@[simp] theorem fiberEquivOrbit_val (y : {y // forgetMarking k h y = forgetMarking k h x}) :
    (fiberEquivOrbit k h x y).val = y.val := rfl

/-- A choice of marking identifies the fiber with the cosets of its liftable
label permutations. -/
def fiberEquivCosets :
    {y // forgetMarking k h y = forgetMarking k h x} ≃
      t.automorphisms ⧸ stabilizer t.automorphisms x :=
  (markingProjection k h).fiberEquivCosets x

theorem card_fiber_eq_index :
    Nat.card {y // forgetMarking k h y = forgetMarking k h x} =
      (stabilizer t.automorphisms x).index :=
  (markingProjection k h).card_fiber_eq_index x

theorem card_fiber_mul_card_stabilizer :
    Nat.card {y // forgetMarking k h y = forgetMarking k h x} *
      Nat.card (stabilizer t.automorphisms x) = Nat.card t.automorphisms :=
  (markingProjection k h).card_fiber_mul_card_stabilizer x

end

/-- Exactly one marking survives on this tensor class if and only if all
its label permutations lift. -/
theorem card_fiber_eq_one_iff (P : Realization.{u,v,w} k h) :
    Nat.card {y // forgetMarking k h y = Quotient.mk (tensorSetoid k h) P} = 1 ↔
      ∀ σ, P.Carries P σ := by
  rw [← forgetMarking_mk,card_fiber_eq_index,Subgroup.index_eq_one,Subgroup.eq_top_iff']
  exact forall_congr' (mem_stabilizer_iff k h P)

/-- The fiber has the maximum size exactly when every autoequivalence
fixes the labels. -/
theorem card_fiber_eq_full_iff (P : Realization.{u,v,w} k h) :
    Nat.card {y // forgetMarking k h y = Quotient.mk (tensorSetoid k h) P} =
      Nat.card t.automorphisms ↔ ∀ σ, P.Carries P σ → σ = 1 := by
  let x := Quotient.mk (markedSetoid k h) P
  let S := stabilizer t.automorphisms x
  have q : Nat.card S = 1 ↔ ∀ σ, P.Carries P σ → σ = 1 := by
    rw [Subgroup.card_eq_one,Subgroup.eq_bot_iff_forall]
    exact forall_congr' fun σ => imp_congr_left (mem_stabilizer_iff k h P σ)
  rw [← q,← forgetMarking_mk]
  have c := card_fiber_mul_card_stabilizer k h x
  change _ * Nat.card S = _ at c
  constructor
  · intro full
    rw [full] at c
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (c.trans (mul_one _).symm)
  · intro free
    rwa [free,mul_one] at c

theorem finite_fiber (z : Quotient (tensorSetoid.{u,v} k h)) :
    Finite {y // forgetMarking k h y = z} :=
  (markingProjection k h).finite_fiber z

theorem card_fiber_dvd (z : Quotient (tensorSetoid.{u,v} k h)) :
    Nat.card {y // forgetMarking k h y = z} ∣ Nat.card t.automorphisms :=
  (markingProjection k h).card_fiber_dvd z

/-- Finiteness of either collection of classes is sufficient for the other. -/
theorem finite_marked_iff_finite_tensor :
    Finite (Quotient (markedSetoid.{u,v} k h)) ↔ Finite (Quotient (tensorSetoid.{u,v} k h)) :=
  (markingProjection k h).finite_iff

/-- Burnside's formula counts unmarked tensor classes by summing over the
marked realizations on which a given label permutation lifts. -/
theorem count_tensor [Fintype t.automorphisms] [Finite (Quotient (markedSetoid.{u,v} k h))] :
    Nat.card (Quotient (tensorSetoid.{u,v} k h)) * Nat.card t.automorphisms =
      ∑ σ : t.automorphisms, Nat.card (fixedBy (Quotient (markedSetoid.{u,v} k h)) σ) :=
  (markingProjection k h).sum_fixed

end CatLib.FusionTable.Realization
