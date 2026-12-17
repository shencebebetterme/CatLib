/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenE6.Inverses
public import CatLib.FusionCategory.FusionMultiplicity.Associator

/-! # The even E₆ fusion multiplicities and supported recoupling matrices -/

@[expose] public section
noncomputable section
open CatLib.FusionMultiplicity
namespace CatLib.EvenE6

abbrev Slot := Fin 2
abbrev ChannelPath := Path Label Slot

def rules : Rules Label Slot where
  unit := 0
  unitSlot := 0
  allows a b c i := decide (i.val < multiplicity a b c)
  unit_left := by decide
  unit_right := by decide

theorem multiplicity_le_two : ∀ a b c, multiplicity a b c ≤ 2 := by decide

theorem slots_card (a b c : Label) :
    Fintype.card {i : Slot // rules.allows a b c i} = multiplicity a b c := by
  let e : {i : Slot // rules.allows a b c i} ≃ Fin (multiplicity a b c) :=
    { toFun := fun i => ⟨i.val.val, of_decide_eq_true i.property⟩
      invFun := fun i => ⟨Fin.castLE (multiplicity_le_two a b c) i, decide_eq_true i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem vacuum_unique (a : Label) (i : Slot) : rules.allows a a rules.unit i = decide (i = rules.unitSlot) := by
  decide +revert

abbrev Table := Label → Label → Label → Label → Label → ℕ → ℕ → Label → ℕ → ℕ → ℂ

/-- Extend a table by zero on every forbidden path. -/
def supported (K : Table) (a b c e : Label) (x y : ChannelPath) : ℂ :=
  if rules.leftValid a b c e x ∧ rules.rightValid a b c e y then
    K a b c e x.1 x.2.1.val x.2.2.val y.1 y.2.1.val y.2.2.val
  else 0

theorem supported_legal (K : Table) (a b c e : Label) (x y : ChannelPath) :
    supported K a b c e x y ≠ 0 → rules.leftValid a b c e x ∧ rules.rightValid a b c e y := by
  intro h
  by_contra hn
  exact h (ite_eq_right hn)

theorem sum_two_slots (a b c d e f : Label) (g : ℕ → ℕ → ℂ) :
    (∑ i : Slot, ∑ j : Slot, if i.val < multiplicity a b c ∧ j.val < multiplicity d e f
      then g i.val j.val else 0) = ∑ i : Fin (multiplicity a b c), ∑ j : Fin (multiplicity d e f), g i j := by
  generalize hn : multiplicity a b c = n
  generalize hm : multiplicity d e f = m
  have h₁ : n ≤ 2 := hn ▸ multiplicity_le_two a b c
  have h₂ : m ≤ 2 := hm ▸ multiplicity_le_two d e f
  interval_cases n <;> interval_cases m <;> simp [Fin.sum_univ_two]

theorem sum_one_slot (a b c : Label) (f : ℕ → ℂ) :
    (∑ i : Slot, if i.val < multiplicity a b c then f i.val else 0) = ∑ i : Fin (multiplicity a b c), f i := by
  generalize hn : multiplicity a b c = n
  have h₁ : n ≤ 2 := hn ▸ multiplicity_le_two a b c
  interval_cases n <;> simp [Fin.sum_univ_two]

theorem sum_three_slots (a b c d e f u v w : Label) (g : ℕ → ℕ → ℕ → ℂ) :
    (∑ i : Slot, ∑ j : Slot, ∑ k : Slot, if i.val < multiplicity a b c ∧ j.val < multiplicity d e f ∧
      k.val < multiplicity u v w then g i.val j.val k.val else 0) =
       ∑ i : Fin (multiplicity a b c), ∑ j : Fin (multiplicity d e f), ∑ k : Fin (multiplicity u v w), g i j k := by
  calc
    _ = ∑ i : Slot, if i.val < multiplicity a b c then
        ∑ j : Fin (multiplicity d e f), ∑ k : Fin (multiplicity u v w), g i j k else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < multiplicity a b c
      · simpa only [hi, true_and, ite_true] using sum_two_slots d e f u v w (g i)
      · simp [hi]
    _ = _ := sum_one_slot a b c (fun i => ∑ j : Fin (multiplicity d e f), ∑ k : Fin (multiplicity u v w), g i j k)

theorem supported_rows (a b c d : Label) (x y : ChannelPath) :
    ∑ z, supported F a b c d x z * supported G a b c d y z =
      if x=y ∧ rules.leftValid a b c d x then 1 else 0 := by
  obtain ⟨x,i,j⟩ := x
  obtain ⟨y,k,l⟩ := y
  by_cases hx : rules.leftValid a b c d (x,i,j)
  · by_cases hy : rules.leftValid a b c d (y,k,l)
    · obtain ⟨hi,hj⟩ : i.val < multiplicity a b x ∧ j.val < multiplicity x c d := by simpa [Rules.leftValid, rules] using hx
      obtain ⟨hk,hl⟩ : k.val < multiplicity a b y ∧ l.val < multiplicity y c d := by simpa [Rules.leftValid, rules] using hy
      have h := left_inverse a b c d x ⟨i.val,hi⟩ ⟨j.val,hj⟩ y ⟨k.val,hk⟩ ⟨l.val,hl⟩
      simp only [Fintype.sum_prod_type]
      calc
        _ = ∑ z : Label, ∑ u : Fin (multiplicity b c z), ∑ v : Fin (multiplicity a z d),
          F a b c d x i j z u v * G a b c d y k l z u v := by
          apply Finset.sum_congr rfl; intro z _
          refine Eq.trans ?_ (sum_two_slots b c z a z d (fun u v => F a b c d x i j z u v * G a b c d y k l z u v))
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          by_cases hr : rules.rightValid a b c d (z,u,v)
          · have hv : u.val < multiplicity b c z ∧ v.val < multiplicity a z d := by simpa [rules, Rules.rightValid] using hr
            simp [supported, hx, hy, hr, hv]
          · have hv : ¬ (u.val < multiplicity b c z ∧ v.val < multiplicity a z d) := by simpa [rules, Rules.rightValid] using hr
            simp [supported, hx, hy, hr, hv]
        _ = _ := by simpa only [hx, and_true, Prod.mk.injEq, Fin.ext_iff] using h
    · have ne : (x,i,j) ≠ (y,k,l) := fun eq => hy (eq ▸ hx)
      simp [supported, hy, ne]
  · simp [supported, hx]

theorem supported_columns (a b c d : Label) (x y : ChannelPath) :
    ∑ z, supported G a b c d z x * supported F a b c d z y =
      if x=y ∧ rules.rightValid a b c d x then 1 else 0 := by
  obtain ⟨x,i,j⟩ := x
  obtain ⟨y,k,l⟩ := y
  by_cases hx : rules.rightValid a b c d (x,i,j)
  · by_cases hy : rules.rightValid a b c d (y,k,l)
    · obtain ⟨hi,hj⟩ : i.val < multiplicity b c x ∧ j.val < multiplicity a x d := by simpa [Rules.rightValid, rules] using hx
      obtain ⟨hk,hl⟩ : k.val < multiplicity b c y ∧ l.val < multiplicity a y d := by simpa [Rules.rightValid, rules] using hy
      have h := right_inverse a b c d x ⟨i.val,hi⟩ ⟨j.val,hj⟩ y ⟨k.val,hk⟩ ⟨l.val,hl⟩
      simp only [Fintype.sum_prod_type]
      calc
        _ = ∑ z : Label, ∑ u : Fin (multiplicity a b z), ∑ v : Fin (multiplicity z c d),
          G a b c d z u v x i j * F a b c d z u v y k l := by
          apply Finset.sum_congr rfl; intro z _
          refine Eq.trans ?_ (sum_two_slots a b z z c d (fun u v => G a b c d z u v x i j * F a b c d z u v y k l))
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          by_cases hr : rules.leftValid a b c d (z,u,v)
          · have hv : u.val < multiplicity a b z ∧ v.val < multiplicity z c d := by simpa [rules, Rules.leftValid] using hr
            simp [supported, hx, hy, hr, hv]
          · have hv : ¬ (u.val < multiplicity a b z ∧ v.val < multiplicity z c d) := by simpa [rules, Rules.leftValid] using hr
            simp [supported, hx, hy, hr, hv]
        _ = _ := by simpa only [hx, and_true, Prod.mk.injEq, Fin.ext_iff] using h
    · have ne : (x,i,j) ≠ (y,k,l) := fun eq => hy (eq ▸ hx)
      simp [supported, hy, ne]
  · simp [supported, hx]

end CatLib.EvenE6
