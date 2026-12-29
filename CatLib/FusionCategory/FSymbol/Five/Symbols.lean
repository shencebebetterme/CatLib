/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:49:56 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Normalized
public import CatLib.FusionCategory.FSymbol.Gauge
public import CatLib.FusionRing.Table.Invariants
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sparse pentagons for multiplicity-free rank-five rules

Label the vacuum by 0. A six-digit integer `stuvxy` denotes the entry
`F s t u v x y` of the change between the two triple trees. The two
extra indices 0 and 1 stand for the constants zero and one, including
all forbidden channels and all admissible channels with a unit input.
A nine-digit integer `stuwvxyqp` indexes `FSymbol.Pentagon` in exactly
its argument order. Packing labels is just a notation for finite data.
-/

@[expose] public section
namespace FSymbol.Five
open CatLib
abbrev Label := Fin 5
abbrev Symbol := Label → Label → Label → Label → Label → Label → ℂ

variable (t : FusionTable 5)

def allows (a b c : Label) := t a b c = 1

instance (a b c : Label) : Decidable (allows t a b c) :=
  inferInstanceAs (Decidable (t a b c = 1))

structure Solution where
  F : Symbol
  supported : Supported (allows t) F
  pentagon : Pentagon F
  normal : Normalized (allows t) 0 F
  inverse : ∃ G, IsInverse (allows t) F G
  left_rule : ∀ a b, allows t 0 a b ↔ a = b
  right_rule : ∀ a b, allows t a 0 b ↔ a = b

def digit (i n : ℕ) : Label := Fin.ofNat 5 (i / n % 10)

def pack (a b c d x y : Label) : ℕ :=
  a.val * 100000 + b.val * 10000 + c.val * 1000 + d.val * 100 + x.val * 10 + y.val

def tag (a b c d x y : Label) : ℕ :=
  if allows t a b x ∧ allows t x c d ∧ allows t b c y ∧ allows t a y d then
    if a = 0 ∨ b = 0 ∨ c = 0 then 1 else pack a b c d x y
  else 0

def Symbol.entry (F : Symbol) (i : ℕ) : ℂ :=
  F (digit i 100000) (digit i 10000) (digit i 1000) (digit i 100) (digit i 10) (digit i 1)

theorem Symbol.entry_pack (F : Symbol) (a b c d x y : Label) :
    entry F (pack a b c d x y) = F a b c d x y := by
  unfold entry
  congr 1 <;> apply Fin.ext <;> simp only [pack,digit,Fin.val_ofNat] <;> omega

namespace Solution
variable {t} (P : Solution t)

def val (i : ℕ) : ℂ :=
  if i = 0 then 0 else if i = 1 then 1 else Symbol.entry P.F i

@[simp] theorem val_zero : P.val 0 = 0 := rfl
@[simp] theorem val_one : P.val 1 = 1 := rfl

theorem val_tag (a b c d x y : Label) :
    P.val (tag t a b c d x y) = P.F a b c d x y := by
  unfold tag
  split
  · rename_i h
    obtain ⟨hx,hxc,hy,hay⟩ := h
    split
    · rename_i e
      rw [val_one]
      obtain ⟨G,i⟩ := P.inverse
      rcases e with rfl|rfl|rfl
      · obtain rfl := (P.left_rule _ _).mp hx
        obtain rfl := (P.left_rule _ _).mp hay
        exact (P.normal.left_unit P.pentagon P.supported i P.left_rule hy).symm
      · obtain rfl := (P.right_rule _ _).mp hx
        obtain rfl := (P.left_rule _ _).mp hy
        exact (P.normal _ _ _ hay).symm
      · obtain rfl := (P.right_rule _ _).mp hxc
        obtain rfl := (P.right_rule _ _).mp hy
        exact (P.normal.right_unit P.pentagon P.supported i P.right_rule hx).symm
    · rename_i e
      have a0 : a.val ≠ 0 := fun h => e (.inl (Fin.ext h))
      have h : 1 < pack a b c d x y := by unfold pack; omega
      simp only [val,ite_eq_right (by omega : pack a b c d x y ≠ 0),
        ite_eq_right h.ne',Symbol.entry_pack]
  · rename_i h
    exact (P.supported.eq_zero h).symm

theorem single {i : ℕ} (h :
    let s := digit i 100000
    let a := digit i 10000
    let b := digit i 1000
    let v := digit i 100
    let x := digit i 10
    let y := digit i 1
    1 < i ∧ allows t s a x ∧ allows t x b v ∧ ∀ z, allows t a b z → allows t s z v → z = y) :
    P.val i ≠ 0 := by
  obtain ⟨h,h₁,h₂,uniq⟩ := h
  obtain ⟨G,inv⟩ := P.inverse
  rw [val,ite_eq_right (by omega : i ≠ 0),ite_eq_right h.ne']
  exact inv.ne_zero P.supported h₁ h₂ uniq

end Solution

abbrev Triple := ℕ × ℕ × ℕ

structure Equation where
  left : ℕ × ℕ
  right : List Triple

def equationAt (a b c d e x y q p : Label) : Equation :=
  let r (j : Label) : Triple :=
    (tag t a b c y x j, tag t a j d e y p, tag t b c d p j q)
  ⟨(tag t x c d e y q,tag t a b q e x p),
    ([r 0,r 1,r 2,r 3,r 4]).filter fun s => s.1 != 0 && s.2.1 != 0 && s.2.2 != 0⟩

def equation (i : ℕ) : Equation := equationAt t
  (digit i 100000000) (digit i 10000000) (digit i 1000000)
  (digit i 100000) (digit i 10000) (digit i 1000)
  (digit i 100) (digit i 10) (digit i 1)

namespace Solution
variable {t} (P : Solution t)

def term (s : Triple) := P.val s.1 * P.val s.2.1 * P.val s.2.2

private theorem drop_zero (l : List Triple) :
    ((l.filter fun s => s.1 != 0 && s.2.1 != 0 && s.2.2 != 0).map P.term).sum =
      (l.map P.term).sum := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.filter_cons]
    split
    · simp only [List.map_cons,List.sum_cons,ih]
    · rename_i h
      simp at h
      rw [List.map_cons,List.sum_cons,ih]
      have e : s.1 = 0 ∨ s.2.1 = 0 ∨ s.2.2 = 0 := by tauto
      rcases e with e|e|e <;> simp [term,e]

theorem sparse (i : ℕ) :
    P.val (equation t i).left.1 * P.val (equation t i).left.2 =
      ((equation t i).right.map P.term).sum := by
  unfold equation equationAt
  dsimp only
  rw [P.drop_zero]
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,term,val_tag,
    Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using!
    (P.pentagon (digit i 100000000) (digit i 10000000) (digit i 1000000)
      (digit i 100000) (digit i 10000) (digit i 1000) (digit i 100)
      (digit i 10) (digit i 1))

end Solution
end FSymbol.Five
