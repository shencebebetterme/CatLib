/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:43:38 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Normalized
public import CatLib.FusionCategory.FSymbol.Gauge
public import CatLib.Models.RankFour.Catalog
public import CatLib.TensorCategory.Recoupling.Pentagon
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Recoupling in the two multiplicity-free rank-four rows with a free involution

The catalogue order is `1,g,X,Y`. The invertible `g` swaps `X,Y`. The
parameter `paired` distinguishes the self-dual even part of SU(2) at
level six from S′, where the two objects are dual to each other.
The unique intermediate channel in every pentagon containing `g`
allows the same reduction to the generating cube in both cases.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FreeInvolution
open FSymbol

abbrev Label := Fin 4
abbrev Symbol := Recoupling.FSymbol Label ℂ
def model : Bool → Model
  | false => .adjointSU2Level6
  | true => .evenPartSPrime

abbrev allows (paired : Bool) (a b c : Label) := (model paired).table a b c = 1
abbrev partner (paired : Bool) : Label := (model paired).dual 2

theorem unit_left : ∀ paired a b, allows paired 0 a b ↔ a = b := by decide
theorem unit_right : ∀ paired a b, allows paired a 0 b ↔ a = b := by decide

/-- A unit equal to a chosen entry whenever that entry is nonzero. -/
def entryUnit (F : Symbol) (a b c d x y : Label) : ℂˣ :=
  if t : F a b c d x y ≠ 0 then Units.mk0 _ t else 1

theorem gauge_pivot (F : Symbol) (g : Label → Label → Label → ℂˣ)
    {a b c d x y : Label} (nz : F a b c d x y ≠ 0)
    (eq : g a b x * g x c d * (g b c y)⁻¹ * (g a y d)⁻¹ * entryUnit F a b c d x y = 1) :
    gauge g F a b c d x y = 1 := by
  have e : (entryUnit F a b c d x y : ℂ) = F a b c d x y := by simp [entryUnit,nz]
  rw [gauge,← e,← Units.val_mul,eq,Units.val_one]

/-- Conditions inherited from an actual unital realization in chosen bases. -/
structure Admissible (paired : Bool) (F : Symbol) : Prop where
  support : Supported (allows paired) F
  pent : FSymbol.Pentagon F
  triangle : Normalized (allows paired) 0 F
  inv : ∃ G, IsInverse (allows paired) F G
  vacuum : F 2 (partner paired) 2 2 0 0 ≠ 0

namespace Admissible
variable {paired : Bool} {F : Symbol} (h : Admissible paired F)
include h

theorem left (a b c : Label) (ok : allows paired a b c := by decide) :
    F 0 a b c a c = 1 :=
  h.triangle.left_unit h.pent h.support h.inv.choose_spec (unit_left paired) ok

theorem right (a b c : Label) (ok : allows paired a b c := by decide) :
    F a b 0 c c b = 1 :=
  h.triangle.right_unit h.pent h.support h.inv.choose_spec (unit_right paired) ok

theorem mid (a b c : Label) (ok : allows paired a b c := by decide) :
    F a 0 b c a b = 1 := h.triangle a b c ok

theorem scalar (a b c d i j : Label)
    (ok : allows paired a b i ∧ allows paired i c d ∧ (∀ t, allows paired b c t → allows paired a t d → t = j) := by decide) :
    F a b c d i j ≠ 0 := h.inv.choose_spec.ne_zero h.support ok.1 ok.2.1 ok.2.2

theorem off (a b c d i j : Label)
    (bad : ¬(allows paired a b i ∧ allows paired i c d ∧ allows paired b c j ∧ allows paired a j d) := by decide) :
    F a b c d i j = 0 := h.support.eq_zero bad

/-- Pentagon with one admissible intermediate label on its long side. -/
theorem path (a b c d e x p z t y : Label)
    (only : ∀ u, allows paired b c u → allows paired a u p → allows paired u d t → u = y := by decide) :
    F x c d e p z * F a b z e x t =
      F a b c p x y * F a y d e p t * F b c d t y z := by
  rw [h.pent,Finset.sum_eq_single y]
  · intro u _ ne
    by_contra hn
    have q := h.support _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have r := h.support _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    exact ne (only _ q.2.2.1 q.2.2.2 r.2.2.1)
  · simp

/-- A nonzero vacuum entry forces all three entries in a one-path
pentagon ending in that channel to be nonzero. -/
theorem vacuum_path (d y : Label) (a : allows paired 2 d 2 := by decide)
    (only : ∀ u, allows paired (partner paired) 2 u → allows paired 2 u 2 →
      allows paired u d 0 → u = y := by decide) :
    F 2 (partner paired) 2 2 0 y * F 2 y d 2 2 0 * F (partner paired) 2 d 0 y 2 ≠ 0 := by
  have w := h.path 2 (partner paired) 2 d 2 0 2 2 0 y only
  rw [h.left 2 d 2 a, one_mul] at w
  exact w ▸ h.vacuum

theorem rescale {u : Label → Label → Label → ℂˣ} (g : UnitalGauge 0 u) :
    Admissible paired (gauge u F) :=
  ⟨h.support.gauge u,h.pent.gauge u,h.triangle.gauge g,⟨_,h.inv.choose_spec.gauge u⟩,
    (gauge_apply_ne_zero_iff _ _ _ _ _ _ _ _).mpr h.vacuum⟩

end Admissible

/-- Tensoring with the unique nontrivial invertible. -/
def toggle : Label → Label := ![1,0,3,2]

theorem toggle_left : ∀ paired a b, allows paired 1 a b ↔ a = toggle b := by decide
theorem toggle_right : ∀ paired a b, allows paired a 1 b ↔ a = toggle b := by decide

theorem first_shift : ∀ paired a b d, allows paired a b d → allows paired (toggle a) b (toggle d) := by decide
theorem last_shift : ∀ paired a b d, allows paired a b d → allows paired a (toggle b) (toggle d) := by decide

namespace Admissible
variable {paired : Bool} {F G : Symbol} (h : Admissible paired F)
include h

theorem moveLeft (b c d x y : Label) :
    F 3 b c d x y * F 1 2 y d 3 (toggle d) =
      F 1 2 b x 3 (toggle x) * F 1 (toggle x) c d x (toggle d) *
      F 2 b c (toggle d) (toggle x) y :=
  h.path _ _ _ _ _ _ _ _ _ _ (fun _ _ p _ => (toggle_left paired _ _).mp p)

theorem moveMiddle (a c d x y : Label) :
    F (toggle a) 2 c d x (toggle y) * F a 1 (toggle y) d (toggle a) y =
      F a 1 2 x (toggle a) 3 * F a 3 c d x y * F 1 2 c y 3 (toggle y) :=
  h.path _ _ _ _ _ _ _ _ _ _ (fun _ p _ _ => (show ∀ paired u, allows paired 1 2 u → u = 3 by decide) paired _ p)

theorem moveRight (a b d x y : Label) :
    F x 2 1 d (toggle d) 3 * F a b 3 d x y =
      F a b 2 (toggle d) x (toggle y) * F a (toggle y) 1 d (toggle d) y *
      F b 2 1 y (toggle y) 3 :=
  h.path _ _ _ _ _ _ _ _ _ _ (fun _ _ _ p => (toggle_right paired _ _).mp p)

/-- The unit blocks carry no information beyond the support. -/
theorem unit_eq (g : Admissible paired G) (a b c d x y : Label) (u : a = 0 ∨ b = 0 ∨ c = 0) :
    F a b c d x y = G a b c d x y := by
  by_cases ok : allows paired a b x ∧ allows paired x c d ∧ allows paired b c y ∧ allows paired a y d
  · obtain ⟨l,m,n,p⟩ := ok
    rcases u with rfl|rfl|rfl
    · obtain rfl := (unit_left paired _ _).mp l
      obtain rfl := (unit_left paired _ _).mp p
      exact (h.left _ _ _ m).trans (g.left _ _ _ m).symm
    · obtain rfl := (unit_right paired _ _).mp l
      obtain rfl := (unit_left paired _ _).mp n
      exact (h.mid _ _ _ m).trans (g.mid _ _ _ m).symm
    · obtain rfl := (unit_right paired _ _).mp m
      obtain rfl := (unit_right paired _ _).mp n
      exact (h.right _ _ _ l).trans (g.right _ _ _ l).symm
  · exact (h.support.eq_zero ok).trans (g.support.eq_zero ok).symm

/-- It suffices to compare the blocks touching the nontrivial invertible
and the recoupling of the triple of label two. -/
theorem ext (g : Admissible paired G)
    (known : ∀ a b c d x y, a = 1 ∨ b = 1 ∨ c = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 2) →
      F a b c d x y = G a b c d x y) : F = G := by
  have first (a d x y : Label) : F a 2 2 d x y = G a 2 2 d x y := by
    fin_cases a
    · exact h.unit_eq g _ _ _ _ _ _ (.inl rfl)
    · exact known _ _ _ _ _ _ (.inl rfl)
    · exact known _ _ _ _ _ _ (by decide)
    change F 3 2 2 d x y = G 3 2 2 d x y
    by_cases ok : allows paired 3 2 x ∧ allows paired x 2 d ∧ allows paired 2 2 y ∧ allows paired 3 y d
    · apply mul_right_cancel₀ (g.scalar 1 2 y d 3 (toggle d)
        ⟨(by decide : ∀ p, allows p 1 2 3) paired,ok.2.2.2,fun _ _ p => (toggle_left paired _ _).mp p⟩)
      have e := h.moveLeft 2 2 d x y
      rw [known 1 _ _ _ _ _ (.inl rfl), known 1 _ _ _ _ _ (.inl rfl),
        known 1 _ _ _ _ _ (.inl rfl), known 2 2 2 _ _ _ (by decide)] at e
      exact e.trans (g.moveLeft _ _ _ _ _).symm
    · exact (h.support.eq_zero ok).trans (g.support.eq_zero ok).symm
  have middle (a b d x y : Label) : F a b 2 d x y = G a b 2 d x y := by
    fin_cases b
    · exact h.unit_eq g _ _ _ _ _ _ (.inr (.inl rfl))
    · exact known _ _ _ _ _ _ (.inr (.inl rfl))
    · exact first _ _ _ _
    change F a 3 2 d x y = G a 3 2 d x y
    by_cases ok : allows paired a 3 x ∧ allows paired x 2 d ∧ allows paired 3 2 y ∧ allows paired a y d
    · have l : allows paired (toggle a) 2 x :=
        (show ∀ p a x, allows p a 3 x → allows p (toggle a) 2 x by decide) paired a x ok.1
      apply mul_left_cancel₀ (g.scalar a 1 2 x (toggle a) 3
        ⟨(by decide : ∀ p i, allows p i 1 (toggle i)) paired _,l,
        fun _ p _ => (by decide : ∀ paired u, allows paired 1 2 u → u = 3) paired _ p⟩)
      apply mul_right_cancel₀ (g.scalar 1 2 2 y 3 (toggle y)
        ⟨(by decide : ∀ p, allows p 1 2 3) paired,ok.2.2.1,fun _ _ p => (toggle_left paired _ _).mp p⟩)
      have e := h.moveMiddle a 2 d x y
      rw [first,known a 1 _ _ _ _ (.inr (.inl rfl)),known a 1 _ _ _ _ (.inr (.inl rfl)),
        known 1 _ _ _ _ _ (.inl rfl)] at e
      exact e.symm.trans (g.moveMiddle _ _ _ _ _)
    · exact (h.support.eq_zero ok).trans (g.support.eq_zero ok).symm
  funext a b c d x y
  fin_cases c
  · exact h.unit_eq g _ _ _ _ _ _ (.inr (.inr rfl))
  · exact known _ _ _ _ _ _ (.inr (.inr (.inl rfl)))
  · exact middle _ _ _ _ _
  change F a b 3 d x y = G a b 3 d x y
  by_cases ok : allows paired a b x ∧ allows paired x 3 d ∧ allows paired b 3 y ∧ allows paired a y d
  · apply mul_left_cancel₀ (g.scalar x 2 1 d (toggle d) 3
      ⟨last_shift paired x 3 d ok.2.1,(by decide : ∀ p i, allows p (toggle i) 1 i) paired _,
        fun _ p _ => (by decide : ∀ paired u, allows paired 2 1 u → u = 3) paired _ p⟩)
    have e := h.moveRight a b d x y
    rw [middle,known _ _ 1 _ _ _ (.inr (.inr (.inl rfl))),
      known _ _ 1 _ _ _ (.inr (.inr (.inl rfl))),
      known _ _ 1 _ _ _ (.inr (.inr (.inl rfl)))] at e
    exact e.trans (g.moveRight _ _ _ _ _).symm
  · exact (h.support.eq_zero ok).trans (g.support.eq_zero ok).symm

end Admissible

/-- The diagonal multiplicities distinguish the involution. The generator
can only map to itself or the other noninvertible label. -/
theorem label_images (paired : Bool) (σ : Label → Label)
    (hσ : ∀ a b c, allows paired a b c ↔ allows paired (σ a) (σ b) (σ c)) :
    σ 1 = 1 ∧ (σ 2 = 2 ∨ σ 2 = 3) := by
  have key : ∀ d x y, ¬allows d x x x → allows d y y y → ¬allows d y x x →
      x = 1 ∧ (y = 2 ∨ y = 3) := by decide
  refine key paired (σ 1) (σ 2) ?_ ?_ ?_
  · rw [← hσ]
    exact (by decide : ∀ d, ¬allows d 1 1 1) paired
  · rw [← hσ]
    exact (by decide : ∀ d, allows d 2 2 2) paired
  · rw [← hσ]
    exact (by decide : ∀ d, ¬allows d 2 1 1) paired

/-- Labels specifying a single matrix entry. -/
abbrev Index := Label × Label × Label × Label × Label × Label

def coeff (F : Symbol) (u : Index) : ℂ :=
  F u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2

/-- Finite list version of propagation by the invertible simple object. -/
theorem Admissible.ext_entries {paired : Bool} {F G : Symbol}
    (h : Admissible paired F) (k : Admissible paired G) {entries : List Index}
    (covers : ∀ a b c d x y,
      ¬(a = 0 ∨ b = 0 ∨ c = 0) →
      (a = 1 ∨ b = 1 ∨ c = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 2)) →
      (allows paired a b x ∧ allows paired x c d ∧ allows paired b c y ∧ allows paired a y d) →
      (a,b,c,d,x,y) ∈ entries)
    (same : ∀ u ∈ entries, coeff F u = coeff G u) : F = G := by
  apply h.ext k
  intro a b c d x y gen
  by_cases u : a = 0 ∨ b = 0 ∨ c = 0
  · exact h.unit_eq k _ _ _ _ _ _ u
  by_cases ok : allows paired a b x ∧ allows paired x c d ∧ allows paired b c y ∧ allows paired a y d
  · exact same _ (covers _ _ _ _ _ _ u gen ok)
  exact (h.support.eq_zero ok).trans (k.support.eq_zero ok).symm

end CatLib.RankFour.FreeInvolution
