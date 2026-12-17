/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenE6.Channels

/-! # Recoupling of the even E₆ fusion category

The checked matrices are extended by zero on forbidden channels. This
supplies the recoupling structure on the whole category of graded vector
spaces and its normalized vacuum entries.
-/

@[expose] public section
noncomputable section
open CatLib.FusionMultiplicity
namespace CatLib.EvenE6

/-- The pathwise pentagon, extended by zero to the common multiplicity index set. -/
theorem supported_pentagon (a b c d e x p z t : Label) (i j k l m n : Slot) :
    (∑ q : ChannelPath, ∑ v : Slot,
      supported F a b c p (x,i,j) q * supported F a q.1 d e (p,q.2.2,k) (t,v,n) *
        supported F b c d t (q.1,q.2.1,v) (z,l,m)) =
    ∑ g : Slot, supported F x c d e (p,j,k) (z,l,g) * supported F a b z e (x,i,g) (t,m,n) := by
  by_cases ok : i.val < multiplicity a b x ∧ j.val < multiplicity x c p ∧ k.val < multiplicity p d e ∧
      l.val < multiplicity c d z ∧ m.val < multiplicity b z t ∧ n.val < multiplicity a t e
  · obtain ⟨hi,hj,hk,hl,hm,hn⟩ := ok
    have cert := pentagon a b c d e x ⟨i.val,hi⟩ p ⟨j.val,hj⟩ ⟨k.val,hk⟩ z ⟨l.val,hl⟩ t ⟨m.val,hm⟩ ⟨n.val,hn⟩
    simp only [Fintype.sum_prod_type]
    refine Eq.trans ?_ (cert.trans ?_)
    · apply Finset.sum_congr rfl; intro y _
      refine Eq.trans ?_ (sum_three_slots b c y a y p y d t (fun h u v =>
        F a b c p x i j y h u * F a y d e p u k t v n * F b c d t y h v z l m))
      apply Finset.sum_congr rfl; intro h _
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      by_cases hh : h.val < multiplicity b c y <;> by_cases hu : u.val < multiplicity a y p <;>
        by_cases hv : v.val < multiplicity y d t <;>
        simp [supported, Rules.leftValid, Rules.rightValid, rules, hi, hj, hk, hl, hm, hn, hh, hu, hv]
    · symm
      refine Eq.trans ?_ (sum_one_slot x z e (fun g => F x c d e p j k z l g * F a b z e x i g t m n))
      apply Finset.sum_congr rfl; intro g _
      by_cases hg : g.val < multiplicity x z e <;>
        simp [supported, Rules.leftValid, Rules.rightValid, rules, hi, hj, hk, hl, hm, hn, hg]
  · simp only [not_and_or] at ok
    rcases ok with h | h | h | h | h | h <;> simp [supported, Rules.leftValid, Rules.rightValid, rules, h]

private def supportedNum
    (K : Label → Label → Label → Label → Label → ℕ → ℕ → Label → ℕ → ℕ → Coeff)
    (a b c e : Label) (x y : ChannelPath) : Coeff :=
  if rules.leftValid a b c e x ∧ rules.rightValid a b c e y then
    K a b c e x.1 x.2.1.val x.2.2.val y.1 y.2.1.val y.2.2.val
  else 0

private theorem eval_forward (a b c e : Label) (x y : ChannelPath) :
    supported F a b c e x y = Coeff.value (supportedNum numerator a b c e x y) / 8 := by
  unfold supported supportedNum F
  split <;> simp

private theorem eval_inverse (a b c e : Label) (x y : ChannelPath) :
    supported G a b c e x y = Coeff.value (supportedNum inverseNumerator a b c e x y) / 8 := by
  unfold supported supportedNum G
  split <;> simp

private theorem triangle_num : ∀ (a b d : Label) (i : Slot), rules.allows a b d i → ∀ q : ChannelPath,
    supportedNum numerator a 0 b d (a,0,i) q = if q=(b,0,i) then eight else 0 := by decide +kernel

/-- The Hagge–Hong recoupling of the category with multiplicities
1, 1 and 2 in the noninvertible square. -/
def recoupling : rules.Recoupling ℂ where
  F := supported F
  G := supported G
  supportF := supported_legal F
  supportG := supported_legal G
  rows := supported_rows
  columns := supported_columns
  triangle a b d i hi q := by
    change supported F a 0 b d (a,0,i) q = if q=(b,0,i) then 1 else 0
    rw [eval_forward, triangle_num a b d i hi]; split <;> norm_num [Coeff.value, eight]
  pentagon := supported_pentagon

private theorem vacuum_num : ∀ a : Label,
    supportedNum numerator a a a a (0,0,0) (0,0,0) = (if a=2 then (-4,4,0,0) else eight) ∧
    supportedNum inverseNumerator a a a a (0,0,0) (0,0,0) = supportedNum numerator a a a a (0,0,0) (0,0,0) := by
  decide +kernel

theorem vacuum_nonzero (a : Label) :
    recoupling.F a a a a (rules.unit,rules.unitSlot,rules.unitSlot) (rules.unit,rules.unitSlot,rules.unitSlot) ≠ 0 := by
  change supported F a a a a (0,0,0) (0,0,0) ≠ 0
  rw [eval_forward, (vacuum_num a).1]
  split
  · have h : (1 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    norm_num [Coeff.value]
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  · norm_num [Coeff.value, eight]

theorem vacuum_inverse (a : Label) :
    recoupling.G a a a a (rules.unit,rules.unitSlot,rules.unitSlot) (rules.unit,rules.unitSlot,rules.unitSlot) =
      recoupling.F a a a a (rules.unit,rules.unitSlot,rules.unitSlot) (rules.unit,rules.unitSlot,rules.unitSlot) := by
  change supported G a a a a (0,0,0) (0,0,0) = supported F a a a a (0,0,0) (0,0,0)
  rw [eval_inverse, eval_forward, (vacuum_num a).2]

end CatLib.EvenE6
