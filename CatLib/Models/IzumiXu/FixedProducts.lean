/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:54:35 +08:00
-/
module

public import CatLib.Models.IzumiXu.FixedSimples
public import CatLib.FusionCategory.FusionMultiplicity.FixedChannels
public import CatLib.Models.RankFive.Verification

/-! # Products of fixed lines

The three pairs of interchanged vertices contribute three copies of each
lift of X to a square. On a one-dimensional channel only the correct
character survives.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Reflection
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject FusionMultiplicity
open CatLib.CyclicTwo (Two)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


abbrev row := RankFive.table .izumiEquivariantization

def parity (a : Fin 5) : ℤ := if negative a then -1 else 1

theorem weight_flip (a : Fin 5) : weight a CyclicTwo.flip = (parity a : ℂ) := by
  simp only [weight,parity]
  split <;> simp

def fixedSlots (a b c : Fin 5) := symmetry.count (stable a) (stable b) (stable c)

theorem reflected_six : ∀ a b c, label a = 3 → label b = 3 → label c = 3 →
    fixedSlots a b c 1 = 6 ∧ fixedSlots a b c CyclicTwo.flip = 0 := by
  decide +kernel

theorem fixed_count : ∀ a b c, a ≠ 2 → b ≠ 2 → c ≠ 2 →
    2 * (row a b c : ℤ) = fixedSlots a b c 1 + (fixedSlots a b c CyclicTwo.flip : ℤ) *
      (parity c * parity a * parity b) := by
  decide +kernel

theorem sum_two {T : Type*} [AddCommMonoid T] (f : Two → T) :
    ∑ g, f g = f 1 + f CyclicTwo.flip := by
  have h : (Finset.univ : Finset Two) = {1,CyclicTwo.flip} := by
    ext g
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact CyclicTwo.cases g
  rw [h,Finset.sum_insert (by decide),Finset.sum_singleton]

theorem lift_product {a b c : Fin 5} (ha : a ≠ 2) (hb : b ≠ 2) (hc : c ≠ 2) :
    fusionMultiplicity ℂ (lift a) (lift b) (lift c) = row a b c := by
  have order : Nat.card Two = 2 := Nat.card_eq_fintype_card.trans card_two
  let : Invertible (Nat.card Two : ℂ) := invertibleOfNonzero (by rw [order]; norm_num)
  have h := symmetry.slot_multiplicity (stable a) (stable b) (stable c)
    (weight a) (weight b) (weight c)
  rw [order,sum_two,show CyclicTwo.flip⁻¹ = CyclicTwo.flip by decide,inv_one,
    map_one,map_one,map_one,weight_flip,weight_flip,weight_flip] at h
  have e := congrArg (Int.cast (R := ℂ)) (fixed_count a b c ha hb hc)
  push_cast at e
  apply Nat.cast_injective (R := ℂ)
  refine h.trans ?_
  rw [← inv_mul_cancel_left₀ (show (2 : ℂ) ≠ 0 by norm_num) (row a b c : ℂ),e]
  norm_num [fixedSlots]

end CatLib.IzumiXu.Reflection
