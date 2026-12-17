/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:49:45 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Subgroup
public import CatLib.TwoCategory.Pointed.Pentagon.Classification

/-! # Multiplicative subgroup families

A normalized trivialization of `π|S` is equivalent to a monoidal
lift of the inclusion from the untwisted scalar skeleton of `S`.
The multiplication on homogeneous components and its associativity
2-cells are the tensorator and the reverse comparison of this lift.

See Décoppet and Yu, https://arxiv.org/abs/2306.08117. Here the
operations are given on individual subgroup labels before taking sums.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

/-- Inverting each comparison 2-cell inverts its pentagon defect. -/
theorem fourCoboundary_inv (j : G → G → G → A) (a b c d : G) :
    fourCoboundary (fun x y z => (j x y z)⁻¹) a b c d =
      (fourCoboundary j a b c d)⁻¹ := by
  simp only [fourCoboundary, div_eq_mul_inv, mul_inv, inv_inv]

namespace Trivialization

variable {S : Subgroup G} {π : G → G → G → G → A}

/-- Multiplication sends the tensor of labels `s,t` to the label `s*t`,
via the pseudonatural tensorator of the subgroup inclusion. -/
def multiplication (A : Type v) [CommGroup A] (S : Subgroup G) :
    targetProduct A S.subtype ⟶ (tensor S A).comp (relabel A S.subtype) :=
  tensorator A S.subtype

/-- A subgroup associator gives the comparison in the opposite direction
to the associativity constraint of the degree inclusion. -/
def associativity (t : Trivialization π S) :
    viaSource A S.subtype ≅ viaTarget A S.subtype :=
  (comparison S.subtype (fun a b c => (t.j a b c)⁻¹)).symm

/-- The scalar of the associativity constraint is exactly `j a b c`. -/
theorem associativity_scalar (t : Trivialization π S) (a b c : S) :
    (t.associativity.hom.as.app ((⟨a⟩,⟨b⟩),⟨c⟩) : A) = t.j a b c :=
  inv_inv _

/-- The strict units and the complete multiplication pentagon assemble
into a monoidal inclusion of the untwisted subgroup skeleton. -/
def inclusion {M : Model G A} (t : Trivialization M.scalar S) :
    Gauge (Model.trivial S A) M S.subtype := by
  refine Gauge.ofCochain (j := fun a b c => (t.j a b c)⁻¹) ?_ ?_
  · constructor <;> intros <;> simp [t.normalized.left,t.normalized.middle,t.normalized.right]
  · intro a b c d
    rw [fourCoboundary_inv]
    change (1 : A) = M.scalar a b c d * (fourCoboundary t.j a b c d)⁻¹
    rw [t.boundary,mul_inv_cancel]

theorem inclusion_iso {M : Model G A} (t : Trivialization M.scalar S) :
    (inclusion t).iso = t.associativity.symm := rfl

/-- Conversely, recover the multiplication cochain from a monoidal inclusion. -/
def ofInclusion {M : Model G A} (F : Gauge (Model.trivial S A) M S.subtype) :
    Trivialization M.scalar S where
  j a b c := (F.iso.scalar a b c)⁻¹
  normalized := by
    constructor <;> intros <;> simp [F.normalized.left,F.normalized.middle,F.normalized.right]
  boundary a b c d := by
    rw [fourCoboundary_inv]
    have h : (1 : A) = M.scalar a b c d * fourCoboundary F.iso.scalar a b c d :=
      F.boundary a b c d
    exact (eq_inv_iff_mul_eq_one).mpr h.symm

/-- The cochain description and the actual coherent monoidal inclusions are equivalent. -/
def inclusionEquiv (M : Model G A) (S : Subgroup G) :
    Trivialization M.scalar S ≃ Gauge (Model.trivial S A) M S.subtype where
  toFun := inclusion
  invFun := ofInclusion
  left_inv t := by
    apply Trivialization.ext
    funext a b c
    exact inv_inv (t.j a b c)
  right_inv F := by
    apply Gauge.ext_scalar
    funext a b c
    exact inv_inv (F.iso.scalar a b c)

end Trivialization

/-- A subgroup inclusion lifts coherently precisely when its obstruction vanishes. -/
theorem inclusion_iff {G A : Type u} [Group G] [CommGroup A] (M : Model G A) (S : Subgroup G) :
    Nonempty (Gauge (Model.trivial S A) M S.subtype) ↔
      (pullback_cocycle M.cocycle S.subtype).cohomologyClass = 0 :=
  (Trivialization.inclusionEquiv M S).symm.nonempty_congr.trans
    (trivialization_iff M.cocycle M.normalized S)

end CatLib.TwoCategory.Pointed.Pentagon
