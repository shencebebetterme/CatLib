/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:21:54 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HallSubcategory
public import CatLib.FusionCategory.Grading.NilpotentSubcategory
public import CatLib.FusionCategory.EssentialImage

/-! # Reduction of the Hall problem to transparent complements -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)

def HasHallFactors {K D : Type*} [Field K] [IsAlgClosed K] [Category* D]
    [FusionCategory K D] [Fintype (SimpleClass D)] (U : ClosedSimpleClasses K D) : Prop :=
  ∀ m n : ℕ, m.Coprime n → U.natOrder = m * n → ∃ S ≤ U, S.natOrder = m

attribute [local instance] fusionCategory

omit [CharZero k] in
/-- Transport a Hall factor from the intrinsic category to the ambient lattice. -/
theorem hasHallFactors_of_intrinsic (S : Sub) [Fintype (SimpleClass S.Category)]
    (h : HasHallFactors (⊤ : ClosedSimpleClasses k S.Category)) : S.HasHallFactors := by
  have e : (⊤ : ClosedSimpleClasses k S.Category).natOrder = S.natOrder := by
    rw [natOrder,fpDim_top]
    rfl
  intro m n cop size
  obtain ⟨T,_,ht⟩ := h m n cop (e.trans size)
  let := T.fusionCategory
  let F := T.property.ι ⋙ S.property.ι
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  refine ⟨FusionImage.classes k F ff,?_,?_⟩
  · apply (property_le_iff ..).mp
    intro X hx
    obtain ⟨Y,⟨i⟩⟩ := (FusionImage.property k F ff X).mp hx
    exact S.isTensor.of_iso i Y.obj.property
  · let := SimpleClass.fintype k T.Category
    rw [natOrder,FusionImage.fpDim,← ht]
    rfl

/-- It suffices to produce a complement for a Hall factor lying entirely
in the Müger center. -/
def TransparentComplements (k : Type*) [Field k] [IsAlgClosed k] (D : Type*) [Category* D]
    [BraidedFusionCategory k D] [Fintype (SimpleClass D)] : Prop :=
  ∀ (Q : ClosedSimpleClasses k D) (m : ℕ), Q ≤ (⊤ : ClosedSimpleClasses k D).centralizer →
    m.Coprime Q.natOrder → (⊤ : ClosedSimpleClasses k D).natOrder = m * Q.natOrder →
    ∃ P : ClosedSimpleClasses k D, P.natOrder = m

variable (proper : ∀ S : ClosedSimpleClasses k C, S < ⊤ → S.HasHallFactors)
  (transparent : TransparentComplements k C)
include nil proper transparent

theorem hall_complement (Q : Sub) (m : ℕ) (cop : m.Coprime Q.natOrder)
    (size : (⊤ : Sub).natOrder = m * Q.natOrder) : ∃ P : Sub, P.natOrder = m := by
  by_cases full : Q.centralizer = ⊤
  · exact transparent Q m ((le_centralizer_iff ..).mpr full.ge) cop size
  let W := Q ⊓ (⊤ : Sub).centralizer
  have eq : Q.centralizer.natOrder = m * W.natOrder := by
    apply Nat.eq_of_mul_eq_mul_left (natOrder_pos nil Q)
    rw [order_centralizer nil,size,mul_comm m Q.natOrder,mul_assoc]
  obtain ⟨P,_,d⟩ := proper Q.centralizer (lt_top_iff_ne_top.mpr full) m W.natOrder
    (cop.of_dvd_right (natOrder_dvd nil inf_le_left)) eq
  exact ⟨P,d⟩

theorem hall_reduction : HasHallFactors (⊤ : Sub) := by
  intro m n cop size
  by_cases one : (⊤ : Sub) = trivial k
  · rw [one,natOrder_trivial] at size
    exact ⟨trivial k,le_top,(natOrder_trivial.trans (Nat.eq_one_of_dvd_one
      (by rw [size]; exact dvd_mul_right ..)).symm)⟩
  obtain ⟨V,r,_,hr,idx⟩ := exists_prime_index nil (⊤ : Sub) one
  have lt : V < ⊤ := lt_top_iff_ne_top.mpr fun h => by
    have := lt_mul_of_one_lt_right (natOrder_pos nil V) hr.one_lt
    exact this.ne ((congrArg natOrder h).trans idx)
  have d : r ∣ m * n := by rw [← size,idx]; exact dvd_mul_left ..
  rcases hr.dvd_mul.mp d with h | h
  · obtain ⟨a,rfl⟩ := h
    have v : V.natOrder = n * a := by
      apply Nat.eq_of_mul_eq_mul_right hr.pos
      rw [← idx,size]
      ring
    obtain ⟨Q,_,hq⟩ := proper V lt n a (cop.symm.of_dvd_right (dvd_mul_left ..)) v
    subst n
    obtain ⟨P,hp⟩ := hall_complement nil proper transparent Q _ cop size
    exact ⟨P,le_top,hp⟩
  obtain ⟨a,rfl⟩ := h
  have v : V.natOrder = m * a := by
    apply Nat.eq_of_mul_eq_mul_right hr.pos
    rw [← idx,size]
    ring
  obtain ⟨P,_,hp⟩ := proper V lt m a (cop.of_dvd_right (dvd_mul_left ..)) v
  exact ⟨P,le_top,hp⟩

end CatLib.ClosedSimpleClasses
