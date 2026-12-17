/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:42:29 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TransparentRepresentation
public import CatLib.FusionCategory.Grading.HallDeequivariantization

/-! # Hall subcategories of a nilpotent braided fusion category

Induct on the global FP dimension. For a transparent factor of composite
order, remove a proper nontrivial Tannakian subcategory. Lift an invariant
Hall factor from the quotient and apply induction once more inside the lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits Deequivariantization
open scoped Classical
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
universe u v w

def HallBelow (k : Type w) [Field k] [IsAlgClosed k] (N : ℕ) : Prop :=
  ∀ (D : Type (max u v)) [CategoryTheory.Category.{v} D] [BraidedFusionCategory k D] [Fintype (SimpleClass D)],
    IsNilpotentFusion D → (⊤ : ClosedSimpleClasses k D).natOrder < N →
      (⊤ : ClosedSimpleClasses k D).HasHallFactors

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (max u v)}
  [CategoryTheory.Category.{v} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
local notation "total" => natOrder (⊤ : ClosedSimpleClasses k C)
variable (nil : IsNilpotentFusion C)
  (ih : HallBelow.{u,v,w} k (⊤ : ClosedSimpleClasses k C).natOrder)

include nil ih
omit [CharZero k] in
theorem HallBelow.proper (S : Sub) (lt : S < ⊤) : S.HasHallFactors := by
  let := BraidedFusionCategory.ofExisting k S.Category
  let := SimpleClass.fintype k S.Category
  apply hasHallFactors_of_intrinsic
  apply ih S.Category (nilpotent_subcategory nil S)
  rw [natOrder,fpDim_top]
  exact natOrder_strictMono nil lt

theorem HallBelow.composite (Q : Sub) (central : Q ≤ (⊤ : Sub).centralizer)
    (large : 1 < Q.natOrder) (comp : ¬ Q.natOrder.Prime) (m : ℕ)
    (cop : m.Coprime Q.natOrder) (size : total = m * Q.natOrder) :
    ∃ P : Sub, P.natOrder = m := by
  obtain ⟨G,group,fin,lo,hi,dvd,F,br,add,lin,full,faithful,ctr⟩ :=
    exists_transparent_representation nil Q central large comp
  let := braidedFusion F ctr
  let := SimpleClass.fintype k (Modules F)
  let V := (⊤ : ClosedSimpleClasses k (Modules F))
  have nilV := nilpotent_modules F ctr nil
  have index : V.natOrder * Nat.card G = total := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul,natOrder_cast nilV,natOrder_cast nil,show V = ⊤ from rfl,fpDim_top,fpDim_top,
      dim_modules F ctr,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have small : V.natOrder < total :=
    (lt_mul_of_one_lt_right (natOrder_pos nilV V) lo).trans_eq index
  obtain ⟨a,ha⟩ := dvd
  have eq : V.natOrder = m * a := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G))
    rw [index,size,ha]
    ring
  have c := cop.of_dvd_right (show a ∣ Q.natOrder by rw [ha]; exact dvd_mul_left ..)
  obtain ⟨S,_,s⟩ := ih (Modules F) nilV small m a c eq
  obtain ⟨T,t⟩ := lift_hall F ctr nil S a (by rwa [s]) (by rw [s]; exact eq)
  rw [s,mul_comm] at t
  have mp : 0 < m := Nat.pos_of_ne_zero fun h => (natOrder_pos nil (⊤ : Sub)).ne'
    (by rw [size,h,zero_mul])
  have lt : T < ⊤ := lt_top_iff_ne_top.mpr fun e =>
    (Nat.mul_lt_mul_of_pos_left hi mp).ne (t.symm.trans ((congrArg natOrder e).trans size))
  obtain ⟨P,_,p⟩ := HallBelow.proper nil ih T lt m (Nat.card G)
    (cop.of_dvd_right (by rw [ha]; exact dvd_mul_right ..)) t
  exact ⟨P,p⟩

theorem HallBelow.step : HasHallFactors (⊤ : Sub) := by
  have sub := HallBelow.proper nil ih
  apply hall_reduction nil sub
  intro Q m central cop size
  rcases (show 1 ≤ Q.natOrder from natOrder_pos nil Q).eq_or_lt with one | large
  · exact ⟨⊤,by rw [size,← one,mul_one]⟩
  by_cases prime : Q.natOrder.Prime
  · exact transparent_prime_complement nil sub Q central prime (pointed_of_prime_order nil Q prime)
      m cop size
  exact HallBelow.composite nil ih Q central large prime m cop size

omit nil ih in
theorem hallBelow_all (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (N : ℕ) :
    HallBelow.{u,v,w} k N := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    intro D cat fus simples nil lt
    exact HallBelow.step nil (ih _ lt)

omit ih in
/-- Every divisor relatively prime to its cofactor occurs as the order of a
fusion subcategory. The subcategory is unique by `hall_unique`. -/
theorem hall_existence : HasHallFactors (⊤ : Sub) :=
  HallBelow.step nil (hallBelow_all.{u,v,w} k _)

end CatLib.ClosedSimpleClasses
