/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:45:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedIsingCoordinates
public import CatLib.FusionCategory.Witt.FieldRepresentatives
public import CatLib.FusionCategory.Witt.WeakField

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

/-- Transfer a subgroup specified by the possible sizes of pointed representatives. -/
theorem fieldComparison_sizes {S : AddSubgroup (WittGroup k)} {T : AddSubgroup (WittGroup ℂ)}
    (sizes : ℕ → ℕ) (s : ∀ x, x ∈ S ↔ ∃ i, Presents x (sizes i))
    (t : ∀ x, x ∈ T ↔ ∃ i, Presents x (sizes i)) :
    S.map (fieldComparison k).toAddMonoidHom = T := by
  refine (AddSubgroup.map_equiv_eq_comap_symm (fieldComparison k) _).trans ?_
  ext x
  change (fieldComparison k).symm x ∈ S ↔ _
  rw [s,t]
  exact exists_congr fun i => by
    rw [← fieldComparison_presents,(fieldComparison k).apply_symm_apply]

theorem fieldComparison_pointed :
    (pointedSubgroup k).map (fieldComparison k).toAddMonoidHom = pointedSubgroup ℂ :=
  fieldComparison_sizes k id (fun _ => presents_iff) (fun _ => presents_iff)

theorem fieldComparison_primary (p : Nat.Primes) :
    (pointedPrimary k p).map (fieldComparison k).toAddMonoidHom = pointedPrimary ℂ p :=
  fieldComparison_sizes k (fun i => p.val ^ i) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

theorem fieldComparison_square (p : Nat.Primes) :
    (pointedSquare k p).map (fieldComparison k).toAddMonoidHom = pointedSquare ℂ p :=
  fieldComparison_sizes k (fun i => (p.val ^ i)^2) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- The overlap consists exactly of the square-dimensional two-primary classes. -/
theorem pointed_ising_intersection :
    isingSubgroup k ⊓ pointedSubgroup k = pointedSquare k ⟨2,Nat.prime_two⟩ := by
  apply AddSubgroup.map_injective (f:=(fieldComparison k).toAddMonoidHom)
    (fieldComparison k).injective
  rw [AddSubgroup.map_inf _ _ _ (fieldComparison k).injective,fieldComparison_ising,
    fieldComparison_pointed,fieldComparison_square,pointedSquare_two,Fermionic.isingSubgroup_eq,
    Signature.pointed_intersection]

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
theorem weak_coordinates {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {X : Model K}
    (w : IsWeaklyGroupTheoreticalFusion K X.C) :
    ∃! a, (pointedIsingCoordinatesOver K a).val = classOf X :=
  Coordinates.unique _ (weak_mem_pointed_ising_over (X:=X) w)

theorem weak_exponent {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {X : Model K}
    (w : IsWeaklyGroupTheoreticalFusion K X.C) : 16 • classOf X = 0 :=
  pointed_ising_exponent (weak_mem_pointed_ising_over (X:=X) w)

end CatLib.Witt
