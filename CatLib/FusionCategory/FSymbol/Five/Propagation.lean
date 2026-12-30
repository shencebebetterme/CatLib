/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:55:08 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Symbols
public import Mathlib.Algebra.Group.AddChar

/-!
# Multiplicative elimination in a sparse pentagon system

On a path with only one surviving summand, the pentagon equates a product
of two entries with a product of three. If four entries are known units,
the fifth is their Laurent monomial. A schedule supplies pairs consisting
of an entry to determine and a pentagon index. The checker tests the path,
the previously determined entries and the additive identity of exponents.
-/

@[expose] public section
namespace FSymbol.Five
open CatLib

abbrev Schedule := List (ℕ × ℕ)

/-- The other four positions have already been determined. -/
def isolates (known : List ℕ) (i a b c d e : ℕ) : Bool :=
  (i == a && known.contains b && known.contains c && known.contains d && known.contains e) ||
  (i == b && known.contains a && known.contains c && known.contains d && known.contains e) ||
  (i == c && known.contains a && known.contains b && known.contains d && known.contains e) ||
  (i == d && known.contains a && known.contains b && known.contains c && known.contains e) ||
  (i == e && known.contains a && known.contains b && known.contains c && known.contains d)

variable (t : FusionTable 5) {W : Type*} [Add W] [DecidableEq W] (w : ℕ → W)

def verifies (known : List ℕ) (i j : ℕ) : Bool :=
  match equation t j with
  | ⟨(a,b),[(c,d,e)]⟩ =>
    isolates known i a b c d e && decide (w a + w b = w c + w d + w e)
  | _ => false

def valid : List ℕ → Schedule → Bool
  | _, [] => true
  | known, (i,j) :: tail => verifies t w known i j && valid (i :: known) tail

namespace Solution
variable {t w} (P : Solution t) {φ : W → ℂ}
  (nz : ∀ x, φ x ≠ 0) (mul : ∀ x y, φ (x+y) = φ x * φ y)
include nz mul

private theorem determine {known : List ℕ} {i j : ℕ} (check : verifies t w known i j = true)
    (h : ∀ k ∈ known, P.val k = φ (w k)) : P.val i = φ (w i) := by
  unfold verifies at check
  split at check
  · rename_i a b c d e eq
    obtain ⟨m,f⟩ := Bool.and_eq_true_iff.mp check
    have good : φ (w a) * φ (w b) = φ (w c) * φ (w d) * φ (w e) := by
      rw [← mul,← mul,← mul,of_decide_eq_true f]
    have u := P.sparse j
    rw [eq] at u
    change P.val a * P.val b = P.val c * P.val d * P.val e + 0 at u
    rw [add_zero] at u
    simp only [isolates,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,or_assoc] at m
    rcases m with ⟨⟨⟨⟨rfl,hb⟩,hc⟩,hd⟩,he⟩ | ⟨⟨⟨⟨rfl,ha⟩,hc⟩,hd⟩,he⟩ |
      ⟨⟨⟨⟨rfl,ha⟩,hb⟩,hd⟩,he⟩ | ⟨⟨⟨⟨rfl,ha⟩,hb⟩,hc⟩,he⟩ | ⟨⟨⟨⟨rfl,ha⟩,hb⟩,hc⟩,hd⟩
    · rw [h _ hb,h _ hc,h _ hd,h _ he] at u
      exact mul_right_cancel₀ (nz _) (u.trans good.symm)
    · rw [h _ ha,h _ hc,h _ hd,h _ he] at u
      exact mul_left_cancel₀ (nz _) (u.trans good.symm)
    · rw [h _ ha,h _ hb,h _ hd,h _ he] at u
      exact mul_right_cancel₀ (nz _) (mul_right_cancel₀ (nz _) (u.symm.trans good))
    · rw [h _ ha,h _ hb,h _ hc,h _ he] at u
      exact mul_left_cancel₀ (nz _) (mul_right_cancel₀ (nz _) (u.symm.trans good))
    · rw [h _ ha,h _ hb,h _ hc,h _ hd] at u
      exact mul_left_cancel₀ (mul_ne_zero (nz _) (nz _)) (u.symm.trans good)
  · contradiction

/-- Each recorded Laurent monomial is forced by the original pentagon equations. -/
theorem propagate (known : List ℕ) (steps : Schedule)
    (check : valid t w known steps = true) (init : ∀ i ∈ known, P.val i = φ (w i)) :
    ∀ i ∈ known ++ steps.map Prod.fst, P.val i = φ (w i) := by
  induction steps generalizing known with
  | nil => simpa using init
  | cons p tail ih =>
    obtain ⟨i,j⟩ := p
    rw [valid,Bool.and_eq_true] at check
    have step := P.determine nz mul check.1 init
    have next := ih (i :: known) check.2 (by simp only [List.forall_mem_cons]; exact ⟨step,init⟩)
    intro k hk
    apply next
    simp only [List.mem_append,List.map_cons,List.mem_cons] at hk ⊢
    tauto

end Solution

/-- Propagate an additive character from the free parameters alone.
The unit and gauge pivots have weight zero. The character law therefore
supplies their initial values, and the group law supplies nonvanishing
on every entry. No independence of the parameters is required. -/
theorem Solution.propagate_character {t : FusionTable 5} (P : Solution t)
    {A B : Type*} [AddGroup A] [DecidableEq A] {weights : ℕ → A}
    (χ : AddChar A ℂ) (parameters : List ℕ) (pivots : List (ℕ × B)) (steps : Schedule)
    (check : valid t weights (1 :: parameters ++ pivots.map Prod.fst) steps = true)
    (zero : weights 1 = 0 ∧ ∀ p ∈ pivots, weights p.1 = 0)
    (fixed : ∀ p ∈ pivots, P.val p.1 = 1)
    (init : ∀ i ∈ parameters, P.val i = χ (weights i))
    (i : ℕ) (v : A) (w : (1 :: parameters ++ pivots.map Prod.fst ++ steps.map Prod.fst).contains i =
      true ∧ weights i = v) : P.val i = χ v := by
  obtain ⟨inside,rfl⟩ := w
  refine P.propagate (fun x => (χ.val_isUnit x).ne_zero) χ.map_add_eq_mul
    _ _ check ?_ i (List.contains_iff_mem.mp inside)
  simp only [List.mem_append,List.mem_cons,List.mem_map]
  rintro j ((rfl | hj) | ⟨p,hp,rfl⟩)
  · rw [zero.1,P.val_one,χ.map_zero_eq_one]
  · exact init j hj
  · rw [zero.2 p hp,fixed p hp,χ.map_zero_eq_one]

end FSymbol.Five
