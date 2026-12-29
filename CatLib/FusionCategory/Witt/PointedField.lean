/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:45:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedIsingCoordinates
public import CatLib.FusionCategory.Witt.FieldRepresentatives

/-! # Pointed and Ising coordinates in characteristic zero

Descent to an algebraic closure of the rationals preserves the dimensions
of pointed representatives. The primary coordinates therefore describe
the same subgroups for an algebraically closed field in any universe.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open Signature.Pointed
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

theorem presents_iff_representative (x : WittGroup k) (n : ℕ) :
    Presents x n ↔ HasRepresentative x n n := by
  constructor
  · rintro ⟨X,rfl,p,d⟩
    exact ⟨X,rfl,Nat.cast_injective (R:=ℝ) ((X.pointed_iff_nat_card.mp p).symm.trans d),d⟩
  rintro ⟨X,rfl,rfl,d⟩
  exact ⟨X,rfl,X.pointed_iff_nat_card.mpr d,d⟩

theorem fieldComparison_presents (x : WittGroup k) (n : ℕ) :
    Presents (fieldComparison k x) n ↔ Presents x n := by
  rw [presents_iff_representative,presents_iff_representative,fieldComparison_representative]

theorem fieldComparison_pointed :
    (pointedSubgroup k).map (fieldComparison k).toAddMonoidHom = pointedSubgroup ℂ := by
  refine (AddSubgroup.map_equiv_eq_comap_symm (fieldComparison k) _).trans ?_
  ext x
  change (fieldComparison k).symm x ∈ pointedSubgroup k ↔ _
  rw [presents_iff,presents_iff]
  exact exists_congr fun n => by
    rw [← fieldComparison_presents,(fieldComparison k).apply_symm_apply]

theorem fieldComparison_primary (p : Nat.Primes) :
    (pointedPrimary k p).map (fieldComparison k).toAddMonoidHom = pointedPrimary ℂ p := by
  refine (AddSubgroup.map_equiv_eq_comap_symm (fieldComparison k) _).trans ?_
  ext x
  change (∃ i : ℕ, Presents ((fieldComparison k).symm x) (p.val^i)) ↔
    ∃ i : ℕ, Presents x (p.val^i)
  exact exists_congr fun i => by
    rw [← fieldComparison_presents,(fieldComparison k).apply_symm_apply]

theorem fieldComparison_sup :
    (pointedSubgroup k ⊔ isingSubgroup k).map (fieldComparison k).toAddMonoidHom =
      pointedSubgroup ℂ ⊔ isingSubgroup ℂ := by
  rw [AddSubgroup.map_sup,fieldComparison_pointed,fieldComparison_ising]

/-- Restrict the field comparison to one of the identified subgroups. -/
def comparisonSubgroup {A : AddSubgroup (WittGroup k)} {B : AddSubgroup (WittGroup ℂ)}
    (e : A.map (fieldComparison k).toAddMonoidHom = B) : B ≃+ A :=
  (AddEquiv.addSubgroupCongr e.symm).trans
    (A.equivMapOfInjective _ (fieldComparison k).injective).symm

theorem comparisonSubgroup_val {A : AddSubgroup (WittGroup k)} {B : AddSubgroup (WittGroup ℂ)}
    (e : A.map (fieldComparison k).toAddMonoidHom = B) (a : B) :
    fieldComparison k (comparisonSubgroup k e a).val = a.val :=
  congrArg Subtype.val ((A.equivMapOfInjective _ (fieldComparison k).injective).apply_symm_apply
    (AddEquiv.addSubgroupCongr e.symm a))

/-- Explicit finite coefficient groups for each primary subgroup. -/
def pointedBlockEquivOver (p : Nat.Primes) : PointedBlock p ≃+ pointedPrimary k p :=
  (pointedBlockEquiv p).trans (comparisonSubgroup k (fieldComparison_primary k p))

def pointedCoordinatesOver : (⨁ p, PointedBlock p) ≃+ pointedSubgroup k :=
  pointedCoordinates.trans (comparisonSubgroup k (fieldComparison_pointed k))

@[simp] theorem pointedCoordinatesOver_of (p : Nat.Primes) (a : PointedBlock p) :
    (pointedCoordinatesOver k (DirectSum.of PointedBlock p a)).val =
      (pointedBlockEquivOver k p a).val := by
  apply (fieldComparison k).injective
  rw [pointedCoordinatesOver,pointedBlockEquivOver,AddEquiv.trans_apply,
    AddEquiv.trans_apply,comparisonSubgroup_val,comparisonSubgroup_val,pointedCoordinates_of]

/-- The Ising generator is chosen compatibly with the pointed coordinates. -/
def isingCoordinatesOver : ZMod 16 ≃+ isingSubgroup k :=
  (SuperWitt.isingEquiv.trans
    (AddEquiv.addSubgroupCongr (SuperWitt.kernel_eq_isingSubgroup ℂ))).trans
    (comparisonSubgroup k (fieldComparison_ising k))

@[simp] theorem isingCoordinatesOver_val (a : ZMod 16) :
    fieldComparison k (isingCoordinatesOver k a).val = (SuperWitt.isingEquiv a).val :=
  comparisonSubgroup_val k (fieldComparison_ising k) _

def pointedIsingCoordinatesOver :
    ((ZMod 16 × ZMod 2) × OddPointedCoordinates) ≃+ ↥(pointedSubgroup k ⊔ isingSubgroup k) :=
  pointedIsingCoordinates.trans (comparisonSubgroup k (fieldComparison_sup k))

@[simp] theorem pointedIsingCoordinatesOver_val (a : ZMod 16) (b : ZMod 2)
    (u : OddPointedCoordinates) :
    fieldComparison k (pointedIsingCoordinatesOver k ((a,b),u)).val =
      a.val • classOf Ising.model + b.val • semionDifference + (pointedOddCoordinates u).val :=
  (comparisonSubgroup_val k (fieldComparison_sup k) _).trans
    (pointedIsingCoordinates_val a b u)

variable {k}

theorem pointed_exponent {x : WittGroup k} (h : x ∈ pointedSubgroup k) : 8 • x = 0 := by
  apply (fieldComparison k).injective
  rw [map_nsmul,map_zero]
  apply eight_nsmul_of_pointed
  rw [← fieldComparison_pointed k]
  exact ⟨x,h,rfl⟩

theorem pointed_ising_exponent {x : WittGroup k}
    (h : x ∈ pointedSubgroup k ⊔ isingSubgroup k) : 16 • x = 0 := by
  apply (fieldComparison k).injective
  rw [map_nsmul,map_zero]
  apply sixteen_nsmul_of_pointed_ising
  rw [← fieldComparison_sup k]
  exact ⟨x,h,rfl⟩

/-- Natale's decomposition now gives unique coordinates on the Witt
classes of weakly group-theoretical categories. -/
theorem weak_coordinates {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Model K}
    (w : IsWeaklyGroupTheoreticalFusion K X.C) :
    ∃! a, (pointedIsingCoordinatesOver K a).val = classOf X := by
  let t := pointedIsingCoordinatesOver K
  obtain ⟨a,e⟩ := t.surjective ⟨classOf X,weak_mem_pointed_ising (Z:=X) w⟩
  exact ⟨a,congrArg Subtype.val e,fun b h => t.injective
    ((Subtype.ext h).trans e.symm)⟩

theorem weak_exponent {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Model K}
    (w : IsWeaklyGroupTheoreticalFusion K X.C) : 16 • classOf X = 0 :=
  pointed_ising_exponent (weak_mem_pointed_ising (Z:=X) w)

end CatLib.Witt
