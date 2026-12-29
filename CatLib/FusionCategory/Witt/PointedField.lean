/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:45:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedIsingCoordinates
public import CatLib.FusionCategory.Fermionic.FieldKernel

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

namespace ChangeField

/-- Transport of a pointed representative preserves its global dimension. -/
theorem transport_presents (K : Type) {L : Type} (M : Type)
    [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L] [CharZero L] [Algebra K L]
    [Field M] [IsAlgClosed M] [CharZero M] [Algebra K M]
    {x : WittGroup L} {n : ℕ} (h : Presents x n) : Presents (transport K L M x) n := by
  obtain ⟨Y,rfl,p,d⟩ := h
  obtain ⟨X,⟨e⟩⟩ := exists_form (K:=K) L Y
  obtain ⟨a,b⟩ := properties L M (Y:=Y) (X:=X) e
  exact ⟨model M X,(transport_class L M (Y:=Y) (X:=X) e).symm,b.mpr p,a.trans d⟩

end ChangeField

namespace SmallForm
variable {K : Type} {L : Type*} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CharZero K] [CharZero L] [Algebra K L] (f : ∀ X : Model L, SmallForm K X)
    (e : K ≃+* algebraicClosure ℚ L) (he : BraidedBaseChange.scalarMap e = algebraMap K L)

theorem equivalence_presents (x : WittGroup L) (n : ℕ) :
    Presents (equivalence f e he x) n ↔ Presents x n := by
  constructor
  · rintro ⟨Y,u,p,d⟩
    obtain ⟨X,a,h⟩ := exists_extension e he Y
    refine ⟨X,(equivalence f e he).injective ?_,(a.pointed (X:=Y) (Y:=X)).mpr p,
      a.common.globalFPDim.symm.trans d⟩
    exact (hom_form (X:=X) ⟨Y,a,h⟩ f).trans u
  rintro ⟨X,rfl,p,d⟩
  exact ⟨(f X).model,(hom_classOf f X).symm,((f X).a.pointed (X:=(f X).model) (Y:=X)).mp p,
    (f X).a.common.globalFPDim.trans d⟩

end SmallForm

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- A single field comparison respects pointed dimension strata and the
Ising subgroup simultaneously. -/
theorem exists_pointed_comparison :
    ∃ t : WittGroup k ≃+ WittGroup ℂ,
      (∀ x n, Presents (t x) n ↔ Presents x n) ∧
      (isingSubgroup k).map t.toAddMonoidHom = isingSubgroup ℂ := by
  obtain ⟨K,b,c,d,⟨e⟩⟩ := BraidedBaseChange.exists_small_field k
  let := (BraidedBaseChange.scalarMap e).toAlgebra
  let j : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let := (j.toRingHom.comp e.toRingHom).toAlgebra
  let f (X : Model k) : SmallForm K X := (SmallForm.exists_form e rfl X).some
  let a := SmallForm.equivalence f e rfl
  let t := ChangeField.transport K K ℂ
  refine ⟨a.trans t,fun x n => ?_,?_⟩
  · rw [← SmallForm.equivalence_presents f e rfl x]
    refine ⟨fun h => ?_,ChangeField.transport_presents K ℂ⟩
    have q : Presents (t.symm (t (a x))) n := ChangeField.transport_presents K K h
    rwa [t.symm_apply_apply] at q
  change (isingSubgroup k).map (t.toAddMonoidHom.comp (SmallForm.hom f)) = _
  rw [← AddSubgroup.map_map,SuperWitt.map_ising_of_descent f e rfl]
  exact ChangeField.map_isingSubgroup K K ℂ

/-- A choice of embedding of the algebraic scalars determines the coordinates. -/
def pointedComparison : WittGroup k ≃+ WittGroup ℂ :=
  (exists_pointed_comparison k).choose

theorem pointedComparison_presents (x : WittGroup k) (n : ℕ) :
    Presents (pointedComparison k x) n ↔ Presents x n :=
  (exists_pointed_comparison k).choose_spec.1 x n

theorem pointedComparison_ising :
    (isingSubgroup k).map (pointedComparison k).toAddMonoidHom = isingSubgroup ℂ :=
  (exists_pointed_comparison k).choose_spec.2

theorem pointedComparison_pointed :
    (pointedSubgroup k).map (pointedComparison k).toAddMonoidHom = pointedSubgroup ℂ := by
  refine (AddSubgroup.map_equiv_eq_comap_symm (pointedComparison k) _).trans ?_
  ext x
  change (pointedComparison k).symm x ∈ pointedSubgroup k ↔ _
  rw [presents_iff,presents_iff]
  exact exists_congr fun n => by
    rw [← pointedComparison_presents,(pointedComparison k).apply_symm_apply]

theorem pointedComparison_primary (p : Nat.Primes) :
    (pointedPrimary k p).map (pointedComparison k).toAddMonoidHom = pointedPrimary ℂ p := by
  refine (AddSubgroup.map_equiv_eq_comap_symm (pointedComparison k) _).trans ?_
  ext x
  change (∃ i : ℕ, Presents ((pointedComparison k).symm x) (p.val^i)) ↔
    ∃ i : ℕ, Presents x (p.val^i)
  exact exists_congr fun i => by
    rw [← pointedComparison_presents,(pointedComparison k).apply_symm_apply]

theorem pointedComparison_sup :
    (pointedSubgroup k ⊔ isingSubgroup k).map (pointedComparison k).toAddMonoidHom =
      pointedSubgroup ℂ ⊔ isingSubgroup ℂ := by
  rw [AddSubgroup.map_sup,pointedComparison_pointed,pointedComparison_ising]

/-- Restrict the field comparison to one of the identified subgroups. -/
def comparisonSubgroup {A : AddSubgroup (WittGroup k)} {B : AddSubgroup (WittGroup ℂ)}
    (e : A.map (pointedComparison k).toAddMonoidHom = B) : B ≃+ A :=
  (AddEquiv.addSubgroupCongr e.symm).trans
    (A.equivMapOfInjective _ (pointedComparison k).injective).symm

theorem comparisonSubgroup_val {A : AddSubgroup (WittGroup k)} {B : AddSubgroup (WittGroup ℂ)}
    (e : A.map (pointedComparison k).toAddMonoidHom = B) (a : B) :
    pointedComparison k (comparisonSubgroup k e a).val = a.val :=
  congrArg Subtype.val ((A.equivMapOfInjective _ (pointedComparison k).injective).apply_symm_apply
    (AddEquiv.addSubgroupCongr e.symm a))

/-- Explicit finite coefficient groups for each primary subgroup. -/
def pointedBlockEquivOver (p : Nat.Primes) : PointedBlock p ≃+ pointedPrimary k p :=
  (pointedBlockEquiv p).trans (comparisonSubgroup k (pointedComparison_primary k p))

def pointedCoordinatesOver : (⨁ p, PointedBlock p) ≃+ pointedSubgroup k :=
  pointedCoordinates.trans (comparisonSubgroup k (pointedComparison_pointed k))

@[simp] theorem pointedCoordinatesOver_of (p : Nat.Primes) (a : PointedBlock p) :
    (pointedCoordinatesOver k (DirectSum.of PointedBlock p a)).val =
      (pointedBlockEquivOver k p a).val := by
  apply (pointedComparison k).injective
  rw [pointedCoordinatesOver,pointedBlockEquivOver,AddEquiv.trans_apply,
    AddEquiv.trans_apply,comparisonSubgroup_val,comparisonSubgroup_val,pointedCoordinates_of]

def pointedIsingCoordinatesOver :
    ((ZMod 16 × ZMod 2) × OddPointedCoordinates) ≃+ ↥(pointedSubgroup k ⊔ isingSubgroup k) :=
  pointedIsingCoordinates.trans (comparisonSubgroup k (pointedComparison_sup k))

@[simp] theorem pointedIsingCoordinatesOver_val (a : ZMod 16) (b : ZMod 2)
    (u : OddPointedCoordinates) :
    pointedComparison k (pointedIsingCoordinatesOver k ((a,b),u)).val =
      a.val • classOf Ising.model + b.val • semionDifference + (pointedOddCoordinates u).val :=
  (comparisonSubgroup_val k (pointedComparison_sup k) _).trans
    (pointedIsingCoordinates_val a b u)

variable {k}

theorem pointed_exponent {x : WittGroup k} (h : x ∈ pointedSubgroup k) : 8 • x = 0 := by
  apply (pointedComparison k).injective
  rw [map_nsmul,map_zero]
  apply eight_nsmul_of_pointed
  rw [← pointedComparison_pointed k]
  exact ⟨x,h,rfl⟩

theorem pointed_ising_exponent {x : WittGroup k}
    (h : x ∈ pointedSubgroup k ⊔ isingSubgroup k) : 16 • x = 0 := by
  apply (pointedComparison k).injective
  rw [map_nsmul,map_zero]
  apply sixteen_nsmul_of_pointed_ising
  rw [← pointedComparison_sup k]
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
