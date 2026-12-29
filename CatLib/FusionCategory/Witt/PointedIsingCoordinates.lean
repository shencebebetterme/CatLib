/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:43:11 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedCoordinates

/-! # Coordinates after adjoining Ising categories

Only the factor at two changes when the pointed subgroup is enlarged
by Ising classes. The independence proof uses the actual intersection
in the categorical Witt group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open scoped DirectSum
local notation "two" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)
local notation "J" => classOf Ising.model

/-- The odd primary coordinates. -/
abbrev OddPointedCoordinates :=
  ⨁ p : {q : Nat.Primes // q ≠ two}, PointedBlock p.val

def pointedOddCoordinates : OddPointedCoordinates ≃+ pointedPrimeTo ℂ two :=
  (DFinsupp.mapRange.addEquiv (fun q : {q // q ≠ two} =>
    pointedBlockEquiv q.val)).trans (pointedPrimeToDecomposition ℂ two)

theorem pointedIsing_disjoint_odd :
    Disjoint (pointedPrimary ℂ two ⊔ isingSubgroup ℂ) (pointedPrimeTo ℂ two) := by
  rw [AddSubgroup.disjoint_def]
  intro x hx h
  obtain ⟨y,a,z,b,rfl⟩ := AddSubgroup.mem_sup.mp hx
  have t := (pointedSubgroup ℂ).sub_mem (pointedPrimeTo_le ℂ two h) (pointedPrimary_le ℂ two a)
  rw [add_sub_cancel_left] at t
  have u : z ∈ pointedSquare ℂ two := by
    rw [Signature.Pointed.pointedSquare_two,← Signature.pointed_intersection,
      ← Fermionic.isingSubgroup_eq]
    exact ⟨b,t⟩
  exact AddSubgroup.disjoint_def.mp (pointedPrimary_disjoint ℂ two)
    ((pointedPrimary ℂ two).add_mem a (pointedSquare_le ℂ two u)) h

/-- The independent generators are Ising, the difference of the semion
and the Ising square, and the odd primary lines and norm planes. -/
def pointedIsingCoordinates :
    ((ZMod 16 × ZMod 2) × OddPointedCoordinates) ≃+
      ↥(pointedSubgroup ℂ ⊔ isingSubgroup ℂ) :=
  ((pointedIsingTwoEquiv.prodCongr pointedOddCoordinates).trans
    (Coordinates.combine pointedIsing_disjoint_odd)).trans
      (AddEquiv.addSubgroupCongr (by
        rw [sup_right_comm]
        exact congrArg (· ⊔ isingSubgroup ℂ) (pointedPrimary_sup ℂ two)))

@[simp] theorem pointedIsingCoordinates_val (a : ZMod 16) (b : ZMod 2)
    (u : OddPointedCoordinates) :
    (pointedIsingCoordinates ((a,b),u)).val =
      a.val • (J) + b.val • semionDifference + (pointedOddCoordinates u).val :=
  congrArg (· + (pointedOddCoordinates u).val) (pointedIsingTwoEquiv_val a b)

private theorem smul_zmod {m n : ℕ} (h : m ∣ n) (a : ZMod m) : n • a = 0 := by
  rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff n m).mpr h,zero_mul]

theorem eight_nsmul_of_pointed {x : WittGroup ℂ} (h : x ∈ pointedSubgroup ℂ) :
    8 • x = 0 := by
  obtain ⟨a,e⟩ := pointedCoordinates.surjective ⟨x,h⟩
  have z : 8 • a = 0 := by
    apply DFinsupp.ext
    intro p
    rw [DFinsupp.smul_apply,DFinsupp.zero_apply]
    apply Prod.ext
    · exact smul_zmod (by split_ifs <;> decide) (a p).1
    · exact smul_zmod (by split_ifs <;> decide) (a p).2
  have w := congrArg pointedCoordinates z
  rw [map_nsmul,e,map_zero] at w
  exact congrArg Subtype.val w

theorem sixteen_nsmul_of_pointed_ising {x : WittGroup ℂ}
    (h : x ∈ pointedSubgroup ℂ ⊔ isingSubgroup ℂ) : 16 • x = 0 := by
  rw [Fermionic.isingSubgroup_eq] at h
  obtain ⟨y,a,z,b,rfl⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨i,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp b
  rw [smul_add,smul_comm 16 i,Fermionic.period,smul_zero,add_zero,
    show 16 = 2 * 8 by rfl,mul_smul,eight_nsmul_of_pointed a,smul_zero]

end CatLib.Witt
