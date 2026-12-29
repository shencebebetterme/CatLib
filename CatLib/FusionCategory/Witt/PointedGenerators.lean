/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:34:50 +08:00
-/
module

public import CatLib.Models.WZW.WittGeneration.PrimeLine
public import CatLib.FusionCategory.Fermionic.WeakGeneration

/-! # Generators and relations of the primary pointed Witt groups

Use the level-one type A category for a metric line and the quadratic norm on
the degree-two finite field for an anisotropic plane. At two the independent
involution is the semion minus the pointed square of the Ising class.
All equalities are in the Witt group of braided fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open Signature.Pointed WZW.Generation
open scoped Classical
local notation "J" => classOf Ising.model
local notation "two" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)

/-- The nonzero involution of square order at the given prime. -/
theorem primary_order (p : Nat.Primes) : addOrderOf (primary p).val = 2 :=
  (AddSubgroup.addOrderOf_coe _).trans (atom p).order

theorem pointedSquare_eq (p : Nat.Primes) (h : p.val ≠ 2) :
    pointedSquare ℂ p = AddSubgroup.zmultiples (primary p).val :=
  pointedSquare_odd h (primary_spec p).1 (addOrderOf_eq_prime_iff.mp (primary_order p)).2

/-- A line is outside the square-dimensional subgroup, independently of
the choice of its quadratic form. -/
theorem line_not_square (p : Nat.Primes) {x : WittGroup ℂ} (a : Presents x p.val) :
    x ∉ pointedSquare ℂ p := by
  rintro ⟨i,h⟩
  let v : Signature.unitary := ⟨x,a.pseudo⟩
  obtain ⟨d,e⟩ := (Presents.signature (x := v) a).mp
    ((Presents.signature (x := v) h).mpr ⟨_,rfl⟩)
  exact (show IsSquare p.val from ⟨d,e.trans (sq d)⟩).not_prime p.property.prime

theorem primeLine_ne_zero (p : Nat.Primes) : (primeLine p).val ≠ 0 := by
  intro e
  apply line_not_square p (primeLine_presents p)
  rw [e]
  exact AddSubgroup.zero_mem _

theorem primeLine_order_one (p : Nat.Primes) (h : p.val % 4 = 1) :
    addOrderOf (primeLine p).val = 2 :=
  addOrderOf_eq_prime_iff.mpr ⟨primeLine_double_one p h,primeLine_ne_zero p⟩

theorem primeLine_order_three (p : Nat.Primes) (h : p.val % 4 = 3) :
    addOrderOf (primeLine p).val = 4 := by
  have z := addOrderOf_eq_prime_iff.mp (primary_order p)
  rw [← primeLine_double_three p h] at z
  exact addOrderOf_eq_prime_pow (p := 2) (n := 1) z.2 ((mul_smul 2 2 _).trans z.1)

theorem semion_order : addOrderOf (primeLine two).val = 8 := by
  have z : addOrderOf (2 • (primeLine two).val) = 4 := by
    rw [semion_double,addOrderOf_nsmul' _ (by decide),Fermionic.ising_order]
    decide
  apply addOrderOf_eq_prime_pow (p := 2) (n := 2)
  · intro h
    have d := addOrderOf_dvd_of_nsmul_eq_zero
      (show 2 • 2 • (primeLine two).val = 0 by rw [← mul_smul]; exact h)
    rw [z] at d
    exact (by decide : ¬ 4 ∣ 2) d
  rw [show 2^(2+1) = 4*2 by decide,mul_smul,← z,addOrderOf_nsmul_eq_zero]

theorem isingSquare_order : addOrderOf (2 • (J)) = 8 := by
  rw [addOrderOf_nsmul' _ (by decide),Fermionic.ising_order]
  decide

/-- An order-two class independent of the even Ising cycle. -/
def semionDifference : WittGroup ℂ := (primeLine two).val - 2 • (J)

theorem semionDifference_not_square : semionDifference ∉ pointedSquare ℂ two := by
  intro h
  have m : 2 • (J) ∈ pointedSquare ℂ two := ⟨1,Signature.square_presents⟩
  apply line_not_square two (primeLine_presents two)
  simpa only [semionDifference,sub_add_cancel] using (pointedSquare ℂ two).add_mem h m

theorem semionDifference_order : addOrderOf semionDifference = 2 := by
  apply addOrderOf_eq_prime_iff.mpr
  constructor
  · rw [semionDifference,smul_sub,semion_double,← mul_smul,show 2*2 = 4 from rfl,sub_self]
  intro z
  apply semionDifference_not_square
  rw [z]
  exact AddSubgroup.zero_mem _

theorem pointedPrimary_two :
    pointedPrimary ℂ two =
      AddSubgroup.zmultiples (2 • (J)) ⊔ AddSubgroup.zmultiples semionDifference := by
  rw [pointedPrimary_eq ℂ (p := two) (primeLine_presents two),pointedSquare_two]
  apply le_antisymm
  · refine sup_le le_sup_left (AddSubgroup.zmultiples_le.mpr ?_)
    have t := AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples (2 • (J)))
      (AddSubgroup.mem_zmultiples semionDifference)
    simpa only [semionDifference,add_sub_cancel] using t
  refine sup_le le_sup_left (AddSubgroup.zmultiples_le.mpr ?_)
  exact AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
    (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _))

theorem pointedPrimary_one (p : Nat.Primes) (h : p.val % 4 = 1) :
    pointedPrimary ℂ p = AddSubgroup.zmultiples (primary p).val ⊔
      AddSubgroup.zmultiples (primeLine p).val := by
  rw [pointedPrimary_eq ℂ (p := p) (primeLine_presents p),pointedSquare_eq p (by omega)]

theorem pointedPrimary_three (p : Nat.Primes) (h : p.val % 4 = 3) :
    pointedPrimary ℂ p = AddSubgroup.zmultiples (primeLine p).val := by
  rw [pointedPrimary_eq ℂ (p := p) (primeLine_presents p),pointedSquare_eq p (by omega),
    ← primeLine_double_three p h,sup_eq_right,AddSubgroup.zmultiples_le]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

theorem semionDifference_pointed : semionDifference ∈ pointedSubgroup ℂ := by
  apply pointedPrimary_le ℂ two
  rw [pointedPrimary_two]
  exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)

theorem semionDifference_not_ising : semionDifference ∉ isingSubgroup ℂ := by
  intro h
  apply semionDifference_not_square
  rw [pointedSquare_two,← Signature.pointed_intersection,← Fermionic.isingSubgroup_eq]
  exact ⟨h,semionDifference_pointed⟩

theorem pointedPrimary_two_sup_ising :
    pointedPrimary ℂ two ⊔ isingSubgroup ℂ =
      AddSubgroup.zmultiples (J) ⊔ AddSubgroup.zmultiples semionDifference := by
  have h : AddSubgroup.zmultiples (2 • (J)) ≤ AddSubgroup.zmultiples (J) :=
    AddSubgroup.zmultiples_le.mpr (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
  rw [pointedPrimary_two,Fermionic.isingSubgroup_eq,sup_right_comm,sup_eq_right.mpr h]

end CatLib.Witt
