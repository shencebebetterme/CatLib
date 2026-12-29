/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:47:59 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.IntegerSymbols
public import Mathlib.Tactic.Abel

/-! # Transporting pentagon entries by monomial changes of basis

Assign a mark to each vertex of the pentagon. The two endpoint marks
relabel an edge, and the three marks of a triangle permute its fusion
slots with phases. An associator entry acquires the two source phases
minus the two target phases. Every internal triangle occurs with
opposite signs, leaving the same six boundary phases on both sides.

The cancellation works on the integral numerator tables, before
interpreting them over a field.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.IntegerSymbols

variable {r : ℕ} {R : Type} [AddCommMonoid R] (A : IntegerSymbols r R)
local notation "L" => Fin r

/-- A single scalar equation in the pentagon, with the six exterior slots fixed. -/
abbrev PentagonEntry (a b c d e x : L) (i : ℕ) (p : L) (j k : ℕ)
    (z : L) (l : ℕ) (t : L) (m n : ℕ) : Prop :=
  A.leftNumerator a b c d e x p z t i j k l m n =
    A.times A.scale (A.rightNumerator a b c d e x p z t i j k l m n)

/-- Phase multiplication on the integral coordinates. Only compatibility
with addition and multiplication of numerators is required. -/
structure PhaseAction (P : Type*) [AddCommGroup P] where
  act : P → R → R
  id (x : R) : act 0 x = x
  zero (p : P) : act p 0 = 0
  add (p : P) (x y : R) : act p (x + y) = act p x + act p y
  times (p q : P) (x y : R) : A.times (act p x) (act q y) = act (p + q) (A.times x y)

/-- Change of labels and trivalent bases for each assignment of marks. -/
structure Relabeling (J P : Type*) where
  edge : J → J → L ≃ L
  slot (u v w : J) (a b c : L) :
    Fin (A.multiplicity a b c) ≃ Fin (A.multiplicity (edge u v a) (edge v w b) (edge u w c))
  phase : J → J → J → L → L → L → ℕ → P

namespace Relabeling
variable {A} {J P : Type*} [AddCommGroup P] (T : A.Relabeling J P) (φ : A.PhaseAction P)

/-- Transformation law for one associator on a quadrilateral. -/
abbrev Face (u v w z : J) : Prop :=
  ∀ (a b c d x : L) (i : Fin (A.multiplicity a b x)) (j : Fin (A.multiplicity x c d))
    (y : L) (k : Fin (A.multiplicity b c y)) (l : Fin (A.multiplicity a y d)),
    A.numerator a b c d x i j y k l =
      φ.act (T.phase u v w a b x i + T.phase u w z x c d j -
        T.phase v w z b c y k - T.phase u v z a y d l)
        (A.numerator (T.edge u v a) (T.edge v w b) (T.edge w z c) (T.edge u z d)
          (T.edge u w x) (T.slot u v w a b x i) (T.slot u w z x c d j)
          (T.edge v z y) (T.slot v w z b c y k) (T.slot u v z a y d l))

private theorem product {a b c : P} {x y p q : R}
    (hx : x = φ.act a p) (hy : y = φ.act b q) (hc : a + b = c) :
    A.times x y = φ.act c (A.times p q) := by
  rw [hx, hy, φ.times, hc]

private theorem sum_fin (n : ℕ) (f : ℕ → R) :
    sum n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sum]
  | succ n h => rw [sum, h, Fin.sum_univ_castSucc]; rfl

private theorem act_sum {ι : Type} [Fintype ι] (b : P) (f : ι → R) :
    φ.act b (∑ i, f i) = ∑ i, φ.act b (f i) :=
  map_sum (show R →+ R from ⟨⟨φ.act b, φ.zero b⟩, φ.add b⟩) f _

private theorem sum_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {b : P} {f g : ℕ → R}
    (h : ∀ i : Fin m, f i = φ.act b (g (e i))) :
    sum m f = φ.act b (sum n g) := by
  rw [sum_fin, sum_fin, ← Equiv.sum_comp e, act_sum]
  exact Finset.sum_congr rfl fun i _ => h i

private theorem label_reindex (e : L ≃ L) {b : P} {f g : L → R}
    (h : ∀ i, f i = φ.act b (g (e i))) :
    sumLabels f = φ.act b (sumLabels g) := by
  have aux (f : L → R) : sumLabels f = ∑ i, f i := by simp [sumLabels, sum_fin]
  rw [aux, aux, ← Equiv.sum_comp e g, act_sum]
  exact Finset.sum_congr rfl fun i _ => h i

private theorem inner (u k v n h l m : P) :
    (u + k - v - n) + (h + v - l - m) = u + k - n + h - l - m := by abel

private theorem outer (i j h u k n l m : P) :
    (i + j - h - u) + (u + k - n + h - l - m) = i + j + k - l - m - n := by abel

private theorem short (j k l g i m n : P) :
    (j + k - l - g) + (i + g - m - n) = i + j + k - l - m - n := by abel

private theorem pull {b : P} {x y p q : R}
    (h : p = A.times A.scale q) (hx : x = φ.act b p) (hy : y = φ.act b q) :
    x = A.times A.scale y := by
  have e := φ.times 0 b A.scale q
  rw [φ.id, zero_add] at e
  rw [hx, hy, h, e]

variable {U V W X Y : J}
    (f₁ : T.Face φ U V W X) (f₂ : T.Face φ U V X Y) (f₃ : T.Face φ V W X Y)
    (f₄ : T.Face φ U W X Y) (f₅ : T.Face φ U V W Y)
include f₁ f₂ f₃ f₄ f₅

set_option maxHeartbeats 800000 in
/-- A single entry can use its own choice of marks. In particular the
marks may normalize multiplicity indices as well as object labels. -/
theorem transportEntry (a b c d e x : L) (i : Fin (A.multiplicity a b x))
    (p : L) (j : Fin (A.multiplicity x c p)) (k : Fin (A.multiplicity p d e))
    (z : L) (l : Fin (A.multiplicity c d z)) (t : L)
    (m : Fin (A.multiplicity b z t)) (n : Fin (A.multiplicity a t e))
    (h : A.PentagonEntry (T.edge U V a) (T.edge V W b) (T.edge W X c) (T.edge X Y d)
      (T.edge U Y e) (T.edge U W x) (T.slot U V W a b x i) (T.edge U X p)
      (T.slot U W X x c p j) (T.slot U X Y p d e k) (T.edge W Y z)
      (T.slot W X Y c d z l) (T.edge V Y t) (T.slot V W Y b z t m) (T.slot U V Y a t e n)) :
    A.PentagonEntry a b c d e x i p j k z l t m n := by
  let s := T.phase U V W a b x i + T.phase U W X x c p j + T.phase U X Y p d e k -
    T.phase W X Y c d z l - T.phase V W Y b z t m - T.phase U V Y a t e n
  unfold PentagonEntry at h ⊢
  refine pull φ (b := s) h ?_ ?_
  · unfold leftNumerator
    refine label_reindex φ (T.edge V X) fun y => ?_
    refine sum_reindex φ (T.slot V W X b c y) fun w => ?_
    refine sum_reindex φ (T.slot U V X a y p) fun u => ?_
    refine product φ (f₁ a b c p x i j y w u) ?_ (outer _ _ _ _ _ _ _ _)
    exact sum_reindex φ (T.slot V X Y y d t) fun v =>
      product φ (f₂ a y d e p u k t v n) (f₃ b c d t y w v z l m) (inner _ _ _ _ _ _ _)
  · unfold rightNumerator
    exact sum_reindex φ (T.slot U W Y x z e) fun g =>
      product φ (f₄ x c d e p j k z l g) (f₅ a b z e x i g t m n) (short _ _ _ _ _ _ _)

/-- Check the pentagon on transformed input labels. The output label
and the intermediate channels need no separate hypotheses. -/
theorem transport (a b c d : L)
    (h : A.PentagonAt (T.edge U V a) (T.edge V W b) (T.edge W X c) (T.edge X Y d)) :
    A.PentagonAt a b c d := by
  intro e x i p j k z l t m n
  exact T.transportEntry φ f₁ f₂ f₃ f₄ f₅ a b c d e x i p j k z l t m n
    (h _ _ _ _ _ _ _ _ _ _ _)

omit f₁ f₂ f₃ f₄ f₅ in
/-- Normalize the inputs one by one, beginning at the fourth edge.
The next translation may change its predecessor, which has yet to be
normalized. All edges to its right keep their selected representatives. -/
theorem of_orbits {I : Type*} (o : J) (standard : I → L)
    (unitEdge : ∀ a, T.edge o o a = a)
    (cover : ∀ a, ∃ u i, T.edge u o a = standard i)
    (first : ∀ j, T.Face φ j o o o) (second : ∀ j, T.Face φ o j o o)
    (third : ∀ j, T.Face φ o o j o) (last : ∀ j, T.Face φ o o o j)
    (rep : ∀ a b c d, A.PentagonAt (standard a) (standard b) (standard c) (standard d)) :
    A.Pentagon := by
  have one (a : L) (b c d : I) : A.PentagonAt a (standard b) (standard c) (standard d) := by
    obtain ⟨u,i,hi⟩ := cover a
    apply T.transport φ (first u) (first u) (first o) (first u) (first u)
    simp only [hi,unitEdge]
    exact rep i b c d
  have two (a b : L) (c d : I) : A.PentagonAt a b (standard c) (standard d) := by
    obtain ⟨u,i,hi⟩ := cover b
    apply T.transport φ (second u) (second u) (first u) (first o) (second u)
    simp only [hi,unitEdge]
    exact one _ i c d
  have three (a b c : L) (d : I) : A.PentagonAt a b c (standard d) := by
    obtain ⟨u,i,hi⟩ := cover c
    apply T.transport φ (third u) (first o) (second u) (second u) (third u)
    simp only [hi,unitEdge]
    exact two _ _ i d
  intro a b c d
  obtain ⟨u,i,hi⟩ := cover d
  apply T.transport φ (last u) (third u) (third u) (third u) (first o)
  rw [hi]
  exact three _ _ _ i

end Relabeling
end CatLib.FusionMultiplicity.IntegerSymbols
