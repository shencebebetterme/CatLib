/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:38:58 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.VariableSlots

/-! # Checking recoupling identities with a common denominator

All integer computations run over the actual multiplicity spaces.
The pentagon uses the common denominator exactly once on its shorter
side. The evaluation map need not be injective.

This generalizes the integer certificates for the Izumi–Xu category.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity

/-- A pair of recoupling tables and arithmetic for their numerators. -/
structure IntegerSymbols (r : ℕ) (R : Type) where
  multiplicity : Fin r → Fin r → Fin r → ℕ
  scale : R
  times : R → R → R
  numerator : VariableSlots.Table (Fin r) R
  inverseNumerator : VariableSlots.Table (Fin r) R

namespace IntegerSymbols
variable {r : ℕ} {R : Type} [Zero R] [Add R] (A : IntegerSymbols r R)
local notation "Label" => Fin r

def sum : ℕ → (ℕ → R) → R
  | 0, _ => 0
  | n+1, f => sum n f + f n

def sumLabels (f : Label → R) : R :=
  sum r fun i => if h : i < r then f ⟨i,h⟩ else 0

def delta (x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  if (x,i,j) = (y,k,l) then A.times A.scale A.scale else 0

def leftComposite (a b c t x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  sumLabels fun z => sum (A.multiplicity b c z) fun u => sum (A.multiplicity a z t) fun v =>
    A.times (A.numerator a b c t x i j z u v) (A.inverseNumerator a b c t y k l z u v)

def rightComposite (a b c t x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  sumLabels fun z => sum (A.multiplicity a b z) fun u => sum (A.multiplicity z c t) fun v =>
    A.times (A.inverseNumerator a b c t z u v x i j) (A.numerator a b c t z u v y k l)

def leftNumerator (a b c d e x p z t : Label) (i j k l m n : ℕ) : R :=
  sumLabels fun y => sum (A.multiplicity b c y) fun h =>
    sum (A.multiplicity a y p) fun u =>
      A.times (A.numerator a b c p x i j y h u)
        (sum (A.multiplicity y d t) fun v =>
          A.times (A.numerator a y d e p u k t v n) (A.numerator b c d t y h v z l m))

def rightNumerator (a b c d e x p z t : Label) (i j k l m n : ℕ) : R :=
  sum (A.multiplicity x z e) fun g =>
    A.times (A.numerator x c d e p j k z l g) (A.numerator a b z e x i g t m n)

abbrev Rows : Prop := ∀ (a b c t x : Label) (i : Fin (A.multiplicity a b x))
    (j : Fin (A.multiplicity x c t)) (y : Label) (k : Fin (A.multiplicity a b y)) (l : Fin (A.multiplicity y c t)),
    A.leftComposite a b c t x i j y k l = A.delta x i j y k l

abbrev Columns : Prop := ∀ (a b c t x : Label) (i : Fin (A.multiplicity b c x))
    (j : Fin (A.multiplicity a x t)) (y : Label) (k : Fin (A.multiplicity b c y)) (l : Fin (A.multiplicity a y t)),
    A.rightComposite a b c t x i j y k l = A.delta x i j y k l

/-- The matrix equations for four fixed input labels. -/
abbrev PentagonAt (a b c d : Label) : Prop := ∀ (e x : Label) (i : Fin (A.multiplicity a b x))
    (p : Label) (j : Fin (A.multiplicity x c p)) (k : Fin (A.multiplicity p d e))
    (z : Label) (l : Fin (A.multiplicity c d z)) (t : Label)
    (m : Fin (A.multiplicity b z t)) (n : Fin (A.multiplicity a t e)),
    A.leftNumerator a b c d e x p z t i j k l m n =
      A.times A.scale (A.rightNumerator a b c d e x p z t i j k l m n)

abbrev Pentagon : Prop := ∀ (a b c d : Label), A.PentagonAt a b c d

variable {K : Type} [Field K] (value : R → K) (den : K)

/-- Interpretation of numerators and their common denominator in a field. -/
structure Evaluation : Prop where
  zero : value 0 = 0
  add (x y : R) : value (x+y) = value x + value y
  mul (x y : R) : value (A.times x y) = value x * value y
  scale : value A.scale = den
  ne : den ≠ 0

def F : VariableSlots.Table Label K :=
  fun a b c d x i j y k l => value (A.numerator a b c d x i j y k l) / den

def G : VariableSlots.Table Label K :=
  fun a b c d x i j y k l => value (A.inverseNumerator a b c d x i j y k l) / den

namespace Evaluation
variable {A value den} (E : A.Evaluation value den)
include E

theorem sum_value (n : ℕ) (f : ℕ → R) : value (sum n f) = ∑ j : Fin n, value (f j) := by
  induction n with
  | zero => simp [sum,E.zero]
  | succ n ih => rw [sum,E.add,ih,Fin.sum_univ_castSucc]; rfl

theorem sum_labels (f : Label → R) : value (sumLabels f) = ∑ i, value (f i) := by
  simp [sumLabels,E.sum_value]

theorem delta_value (x : Label) (i j : ℕ) (y : Label) (k l : ℕ) :
    value (A.delta x i j y k l) = if (x,i,j) = (y,k,l) then den*den else 0 := by
  unfold delta
  split <;> simp [E.mul,E.scale,E.zero]

theorem left_inverse (proof : A.Rows) (a b c t x : Label) (i : Fin (A.multiplicity a b x)) (j : Fin (A.multiplicity x c t))
    (y : Label) (k : Fin (A.multiplicity a b y)) (l : Fin (A.multiplicity y c t)) :
    (∑ z : Label, ∑ u : Fin (A.multiplicity b c z), ∑ v : Fin (A.multiplicity a z t),
      A.F value den a b c t x i j z u v * A.G value den a b c t y k l z u v) =
      if (x,i.val,j.val) = (y,k.val,l.val) then 1 else 0 := by
  have h := congrArg value (proof a b c t x i j y k l)
  simp only [leftComposite,E.sum_labels,E.sum_value,E.mul,E.delta_value] at h
  simp_rw [F,G,div_mul_div_comm,← Finset.sum_div]
  rw [h]
  split <;> simp [E.ne]

theorem right_inverse (proof : A.Columns) (a b c t x : Label) (i : Fin (A.multiplicity b c x)) (j : Fin (A.multiplicity a x t))
    (y : Label) (k : Fin (A.multiplicity b c y)) (l : Fin (A.multiplicity a y t)) :
    (∑ z : Label, ∑ u : Fin (A.multiplicity a b z), ∑ v : Fin (A.multiplicity z c t),
      A.G value den a b c t z u v x i j * A.F value den a b c t z u v y k l) =
      if (x,i.val,j.val) = (y,k.val,l.val) then 1 else 0 := by
  have h := congrArg value (proof a b c t x i j y k l)
  simp only [rightComposite,E.sum_labels,E.sum_value,E.mul,E.delta_value] at h
  simp_rw [F,G,div_mul_div_comm,← Finset.sum_div]
  rw [h]
  split <;> simp [E.ne]

theorem pentagon (proof : A.Pentagon) (a b c d e x : Label) (i : Fin (A.multiplicity a b x))
    (p : Label) (j : Fin (A.multiplicity x c p)) (k : Fin (A.multiplicity p d e))
    (z : Label) (l : Fin (A.multiplicity c d z)) (t : Label)
    (m : Fin (A.multiplicity b z t)) (n : Fin (A.multiplicity a t e)) :
    (∑ y : Label, ∑ h : Fin (A.multiplicity b c y), ∑ u : Fin (A.multiplicity a y p),
      ∑ v : Fin (A.multiplicity y d t), A.F value den a b c p x i j y h u * A.F value den a y d e p u k t v n *
        A.F value den b c d t y h v z l m) =
    ∑ g : Fin (A.multiplicity x z e), A.F value den x c d e p j k z l g * A.F value den a b z e x i g t m n := by
  have h := congrArg value (proof a b c d e x i p j k z l t m n)
  simp only [leftNumerator,rightNumerator,E.sum_labels,E.sum_value,E.mul,E.scale] at h
  simp_rw [F,div_mul_div_comm,← Finset.sum_div]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [h,mul_div_mul_left _ _ E.ne]

end Evaluation
end IntegerSymbols
end CatLib.FusionMultiplicity
