/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:44:49 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Associator

/-! # Recoupling with variable numbers of multiplicity indices

A table specified on the actual multiplicity spaces can be extended by
zero to a common finite index set. This generalizes the change of index
used in the even E₆ construction to arbitrary finite tables.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity

structure VariableSlots (Label : Type) (slots : ℕ) [DecidableEq Label] where
  unit : Label
  multiplicity : Label → Label → Label → ℕ
  bound (a b c : Label) : multiplicity a b c ≤ slots
  left (a c : Label) : multiplicity unit a c = if a = c then 1 else 0
  right (a c : Label) : multiplicity a unit c = if a = c then 1 else 0

namespace VariableSlots
variable {Label : Type} [DecidableEq Label] [Fintype Label] {slots : ℕ} [NeZero slots]
    (D : VariableSlots Label slots) {𝕜 : Type} [Field 𝕜]
local notation "Slot" => Fin slots
local notation "ChannelPath" => Path Label Slot
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

def rules : Rules Label Slot where
  unit := D.unit
  unitSlot := 0
  allows a b c i := decide (i.val < D.multiplicity a b c)
  unit_left a c i := by
    by_cases h : a = c <;> simp [D.left,h]
  unit_right a c i := by
    by_cases h : a = c <;> simp [D.right,h]

abbrev Table (Label k : Type) := Label → Label → Label → Label → Label → ℕ → ℕ → Label → ℕ → ℕ → k

theorem slots_card (a b c : Label) :
    Fintype.card {i : Slot // D.rules.allows a b c i} = D.multiplicity a b c := by
  let e : {i : Slot // D.rules.allows a b c i} ≃ Fin (D.multiplicity a b c) :=
    { toFun := fun i => ⟨i.val.val, of_decide_eq_true i.property⟩
      invFun := fun i => ⟨Fin.castLE (D.bound a b c) i, decide_eq_true i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- Extend a table by zero on every forbidden path. -/
def supported {𝕜 : Type} [Zero 𝕜] (K : Table Label 𝕜) (a b c e : Label) (x y : ChannelPath) : 𝕜 :=
  if D.rules.leftValid a b c e x ∧ D.rules.rightValid a b c e y then
    K a b c e x.1 x.2.1.val x.2.2.val y.1 y.2.1.val y.2.2.val
  else 0

theorem supported_legal {𝕜 : Type} [Zero 𝕜] (K : Table Label 𝕜) (a b c e : Label) (x y : ChannelPath) :
    D.supported K a b c e x y ≠ 0 → D.rules.leftValid a b c e x ∧ D.rules.rightValid a b c e y := by
  intro h
  by_contra hn
  exact h (ite_eq_right hn)

theorem sum_one_slot (a b c : Label) (f : ℕ → 𝕜) :
    (∑ i : Slot, if i.val < D.multiplicity a b c then f i.val else 0) = ∑ i : Fin (D.multiplicity a b c), f i := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ => Fin.castLE (D.bound a b c) i)
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  · intro i _ j _ h; exact Fin.ext (congrArg (fun z : Slot => z.val) h)
  · intro j hj; exact ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,rfl⟩
  · intros; rfl

theorem sum_two_slots (a b c d e f : Label) (g : ℕ → ℕ → 𝕜) :
    (∑ i : Slot, ∑ j : Slot, if i.val < D.multiplicity a b c ∧ j.val < D.multiplicity d e f
      then g i.val j.val else 0) = ∑ i : Fin (D.multiplicity a b c), ∑ j : Fin (D.multiplicity d e f), g i j := by
  rw [← D.sum_one_slot a b c (fun i => ∑ j : Fin (D.multiplicity d e f), g i j)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < D.multiplicity a b c
  · simpa only [h,true_and,ite_true] using D.sum_one_slot d e f (g i)
  · simp [h]

theorem sum_three_slots (a b c d e f u v w : Label) (g : ℕ → ℕ → ℕ → 𝕜) :
    (∑ i : Slot, ∑ j : Slot, ∑ k : Slot, if i.val < D.multiplicity a b c ∧ j.val < D.multiplicity d e f ∧
      k.val < D.multiplicity u v w then g i.val j.val k.val else 0) =
       ∑ i : Fin (D.multiplicity a b c), ∑ j : Fin (D.multiplicity d e f), ∑ k : Fin (D.multiplicity u v w), g i j k := by
  calc
    _ = ∑ i : Slot, if i.val < D.multiplicity a b c then
        ∑ j : Fin (D.multiplicity d e f), ∑ k : Fin (D.multiplicity u v w), g i j k else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < D.multiplicity a b c
      · simpa only [hi, true_and, ite_true] using D.sum_two_slots d e f u v w (g i)
      · simp [hi]
    _ = _ := D.sum_one_slot a b c (fun i => ∑ j : Fin (D.multiplicity d e f), ∑ k : Fin (D.multiplicity u v w), g i j k)

variable (F G : Table Label 𝕜)

variable (left_inverse : ∀ (a b c t x : Label) (i : Fin (D.multiplicity a b x)) (j : Fin (D.multiplicity x c t))
    (y : Label) (k : Fin (D.multiplicity a b y)) (l : Fin (D.multiplicity y c t)),
    (∑ z : Label, ∑ u : Fin (D.multiplicity b c z), ∑ v : Fin (D.multiplicity a z t),
      F a b c t x i j z u v * G a b c t y k l z u v) =
      if (x,i.val,j.val) = (y,k.val,l.val) then 1 else 0)

variable (right_inverse : ∀ (a b c t x : Label) (i : Fin (D.multiplicity b c x)) (j : Fin (D.multiplicity a x t))
    (y : Label) (k : Fin (D.multiplicity b c y)) (l : Fin (D.multiplicity a y t)),
    (∑ z : Label, ∑ u : Fin (D.multiplicity a b z), ∑ v : Fin (D.multiplicity z c t),
      G a b c t z u v x i j * F a b c t z u v y k l) =
      if (x,i.val,j.val) = (y,k.val,l.val) then 1 else 0)

variable (pentagon : ∀ (a b c d e x : Label) (i : Fin (D.multiplicity a b x))
    (p : Label) (j : Fin (D.multiplicity x c p)) (k : Fin (D.multiplicity p d e))
    (z : Label) (l : Fin (D.multiplicity c d z)) (t : Label)
    (m : Fin (D.multiplicity b z t)) (n : Fin (D.multiplicity a t e)),
    (∑ y : Label, ∑ h : Fin (D.multiplicity b c y), ∑ u : Fin (D.multiplicity a y p),
      ∑ v : Fin (D.multiplicity y d t), F a b c p x i j y h u * F a y d e p u k t v n *
        F b c d t y h v z l m) =
    ∑ g : Fin (D.multiplicity x z e), F x c d e p j k z l g * F a b z e x i g t m n)

include left_inverse in
theorem supported_rows (a b c d : Label) (x y : ChannelPath) :
    ∑ z, D.supported F a b c d x z * D.supported G a b c d y z =
      if x=y ∧ D.rules.leftValid a b c d x then 1 else 0 := by
  obtain ⟨x,i,j⟩ := x
  obtain ⟨y,k,l⟩ := y
  by_cases hx : D.rules.leftValid a b c d (x,i,j)
  · by_cases hy : D.rules.leftValid a b c d (y,k,l)
    · obtain ⟨hi,hj⟩ : i.val < D.multiplicity a b x ∧ j.val < D.multiplicity x c d := by simpa [Rules.leftValid, rules] using hx
      obtain ⟨hk,hl⟩ : k.val < D.multiplicity a b y ∧ l.val < D.multiplicity y c d := by simpa [Rules.leftValid, rules] using hy
      have h := left_inverse a b c d x ⟨i.val,hi⟩ ⟨j.val,hj⟩ y ⟨k.val,hk⟩ ⟨l.val,hl⟩
      simp only [Fintype.sum_prod_type]
      calc
        _ = ∑ z : Label, ∑ u : Fin (D.multiplicity b c z), ∑ v : Fin (D.multiplicity a z d),
          F a b c d x i j z u v * G a b c d y k l z u v := by
          apply Finset.sum_congr rfl; intro z _
          refine Eq.trans ?_ (D.sum_two_slots b c z a z d (fun u v => F a b c d x i j z u v * G a b c d y k l z u v))
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          by_cases hr : D.rules.rightValid a b c d (z,u,v)
          · have hv : u.val < D.multiplicity b c z ∧ v.val < D.multiplicity a z d := by simpa [rules, Rules.rightValid] using hr
            simp [supported, hx, hy, hr, hv]
          · have hv : ¬ (u.val < D.multiplicity b c z ∧ v.val < D.multiplicity a z d) := by simpa [rules, Rules.rightValid] using hr
            simp [supported, hx, hy, hr, hv]
        _ = _ := by simpa only [hx, and_true, Prod.mk.injEq, Fin.ext_iff] using h
    · have ne : (x,i,j) ≠ (y,k,l) := fun eq => hy (eq ▸ hx)
      simp [supported, hy, ne]
  · simp [supported, hx]

include right_inverse in
theorem supported_columns (a b c d : Label) (x y : ChannelPath) :
    ∑ z, D.supported G a b c d z x * D.supported F a b c d z y =
      if x=y ∧ D.rules.rightValid a b c d x then 1 else 0 := by
  obtain ⟨x,i,j⟩ := x
  obtain ⟨y,k,l⟩ := y
  by_cases hx : D.rules.rightValid a b c d (x,i,j)
  · by_cases hy : D.rules.rightValid a b c d (y,k,l)
    · obtain ⟨hi,hj⟩ : i.val < D.multiplicity b c x ∧ j.val < D.multiplicity a x d := by simpa [Rules.rightValid, rules] using hx
      obtain ⟨hk,hl⟩ : k.val < D.multiplicity b c y ∧ l.val < D.multiplicity a y d := by simpa [Rules.rightValid, rules] using hy
      have h := right_inverse a b c d x ⟨i.val,hi⟩ ⟨j.val,hj⟩ y ⟨k.val,hk⟩ ⟨l.val,hl⟩
      simp only [Fintype.sum_prod_type]
      calc
        _ = ∑ z : Label, ∑ u : Fin (D.multiplicity a b z), ∑ v : Fin (D.multiplicity z c d),
          G a b c d z u v x i j * F a b c d z u v y k l := by
          apply Finset.sum_congr rfl; intro z _
          refine Eq.trans ?_ (D.sum_two_slots a b z z c d (fun u v => G a b c d z u v x i j * F a b c d z u v y k l))
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          by_cases hr : D.rules.leftValid a b c d (z,u,v)
          · have hv : u.val < D.multiplicity a b z ∧ v.val < D.multiplicity z c d := by simpa [rules, Rules.leftValid] using hr
            simp [supported, hx, hy, hr, hv]
          · have hv : ¬ (u.val < D.multiplicity a b z ∧ v.val < D.multiplicity z c d) := by simpa [rules, Rules.leftValid] using hr
            simp [supported, hx, hy, hr, hv]
        _ = _ := by simpa only [hx, and_true, Prod.mk.injEq, Fin.ext_iff] using h
    · have ne : (x,i,j) ≠ (y,k,l) := fun eq => hy (eq ▸ hx)
      simp [supported, hy, ne]
  · simp [supported, hx]

include pentagon in
/-- The pathwise pentagon, extended by zero to the common D.multiplicity index set. -/
theorem supported_pentagon (a b c d e x p z t : Label) (i j k l m n : Slot) :
    (∑ q : ChannelPath, ∑ v : Slot,
      D.supported F a b c p (x,i,j) q * D.supported F a q.1 d e (p,q.2.2,k) (t,v,n) *
        D.supported F b c d t (q.1,q.2.1,v) (z,l,m)) =
    ∑ g : Slot, D.supported F x c d e (p,j,k) (z,l,g) * D.supported F a b z e (x,i,g) (t,m,n) := by
  by_cases ok : i.val < D.multiplicity a b x ∧ j.val < D.multiplicity x c p ∧ k.val < D.multiplicity p d e ∧
      l.val < D.multiplicity c d z ∧ m.val < D.multiplicity b z t ∧ n.val < D.multiplicity a t e
  · obtain ⟨hi,hj,hk,hl,hm,hn⟩ := ok
    have cert := pentagon a b c d e x ⟨i.val,hi⟩ p ⟨j.val,hj⟩ ⟨k.val,hk⟩ z ⟨l.val,hl⟩ t ⟨m.val,hm⟩ ⟨n.val,hn⟩
    simp only [Fintype.sum_prod_type]
    refine Eq.trans ?_ (cert.trans ?_)
    · apply Finset.sum_congr rfl; intro y _
      refine Eq.trans ?_ (D.sum_three_slots b c y a y p y d t (fun h u v =>
        F a b c p x i j y h u * F a y d e p u k t v n * F b c d t y h v z l m))
      apply Finset.sum_congr rfl; intro h _
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      by_cases hh : h.val < D.multiplicity b c y <;> by_cases hu : u.val < D.multiplicity a y p <;>
        by_cases hv : v.val < D.multiplicity y d t <;>
        simp [supported, Rules.leftValid, Rules.rightValid, rules, hi, hj, hk, hl, hm, hn, hh, hu, hv]
    · symm
      refine Eq.trans ?_ (D.sum_one_slot x z e (fun g => F x c d e p j k z l g * F a b z e x i g t m n))
      apply Finset.sum_congr rfl; intro g _
      by_cases hg : g.val < D.multiplicity x z e <;>
        simp [supported, Rules.leftValid, Rules.rightValid, rules, hi, hj, hk, hl, hm, hn, hg]
  · simp only [not_and_or] at ok
    rcases ok with h | h | h | h | h | h <;> simp [supported, Rules.leftValid, Rules.rightValid, rules, h]

/-- The finite common slot set gives the same associator on the actual paths. -/
def recoupling (triangle : ∀ (a b d : Label) (i : Slot), D.rules.allows a b d i →
    ∀ q : ChannelPath, D.supported F a D.unit b d (a,0,i) q =
      if q = (b,0,i) then 1 else 0) : D.rules.Recoupling 𝕜 where
  F := D.supported F
  G := D.supported G
  supportF := D.supported_legal F
  supportG := D.supported_legal G
  rows := D.supported_rows F G left_inverse
  columns := D.supported_columns F G right_inverse
  triangle := triangle
  pentagon := D.supported_pentagon F pentagon

end VariableSlots
end CatLib.FusionMultiplicity
