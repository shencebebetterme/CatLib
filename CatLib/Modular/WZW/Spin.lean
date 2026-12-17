/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:05:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculePair
public import CatLib.Modular.WZW.Realizable

/-! # Fundamental representations of type B from the spin square

The spin weights are sign strings, recorded as bits for the two
half-integers. The sum of the all-positive string and the string
positive exactly on the first `j` positions is `ωⱼ` for `j < n`.
The minuscule-pair highest vector realizes this sum in the spin square.
The spin node itself uses the all-positive string in a single copy.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Spin
variable {n : ℕ}

/-- One bit for each sign, with one denoting a positive half-integer. -/
abbrev Signs (n : ℕ) := Fin n → Fin 2

/-- Dynkin coordinates in the order of `CartanMatrix.B`. -/
def label (x : Signs n) (i : Fin n) : ℤ :=
  if h : i.val + 1 < n then (x i).val - ((x ⟨i.val+1,h⟩).val : ℤ)
  else 2 * (x i).val - (1 : ℤ)

theorem label_injective : Function.Injective (label (n := n)) := by
  intro x y h
  funext i
  suffices ∀ l : ℕ, ∀ j : Fin n, n ≤ j.val + l → x j = y j from this n i (by omega)
  intro l
  induction l with
  | zero => intro j hj; omega
  | succ l ih =>
    intro j hj
    have e := congrFun h j
    unfold label at e
    apply Fin.ext
    split at e
    · rename_i hs
      rw [ih ⟨j.val+1,hs⟩ (by simp; omega)] at e
      omega
    · omega

theorem bounded (x : Signs n) (i : Fin n) : -1 ≤ label x i ∧ label x i ≤ 1 := by
  unfold label
  split <;> omega

/-- Adjacent transposition, or a sign reversal at the short node. -/
def reflect (i : Fin n) (x : Signs n) : Signs n :=
  if h : i.val + 1 < n then fun j =>
    if j = i then x ⟨i.val+1,h⟩ else if i.val + 1 = j.val then x i else x j
  else fun j => if j = i then (if x i = 0 then 1 else 0) else x j

theorem reflect_value (i : Fin n) (x : Signs n) (j : Fin n) :
    ((reflect i x j).val : ℤ) = (x j).val +
      (if j = i then -label x i else if i.val + 1 = j.val then label x i else 0) := by
  unfold reflect label
  by_cases h : i.val + 1 < n
  · simp only [dite_eq_left h]
    by_cases e : j = i
    · subst j; simp
    by_cases f : i.val + 1 = j.val
    · have : (⟨i.val+1,h⟩ : Fin n) = j := Fin.ext f
      simp only [ite_eq_right e, ite_eq_left f, this]
      omega
    simp [e,f]
  · simp only [dite_eq_right h]
    by_cases e : j = i
    · subst j
      simp only [ite_true]
      split <;> omega
    simp [e, show i.val + 1 ≠ j.val by omega]

theorem coord (i : Fin n) (x : Signs n) (j : Fin n) :
    label (reflect i x) j = label x j - label x i * CartanMatrix.B n i j := by
  conv_lhs => unfold label
  conv_rhs => lhs; unfold label
  simp only [CartanMatrix.B, Matrix.of_apply, reflect_value, Fin.ext_iff]
  split_ifs <;> omega

/-- The spin orbit at any rank, with explicit integral weights. -/
def orbit {A : Matrix (Fin n) (Fin n) ℤ} (h : A = (CartanMatrix.B n).transpose) :
    MinusculeOrbit A (Signs n) where
  label := ⟨label,label_injective⟩
  reflect := reflect
  coord i x j := by rw [h]; exact coord i x j
  bound := bounded

/-- The highest spin point. -/
def top (n : ℕ) : Signs n := fun _ => 1

/-- The prefix ending at `i` has positive sign. -/
def prefixSigns (i : Fin n) : Signs n := fun j => if j.val ≤ i.val then 1 else 0

theorem top_label (i : Fin n) (hi : i.val + 1 = n) (j : Fin n) :
    label (top n) j = ((Pi.single i 1 : Fin n → ℕ) j : ℤ) := by
  simp only [label, top, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem pair_label (i : Fin n) (hi : i.val + 1 < n) (j : Fin n) :
    label (top n) j + label (prefixSigns i) j = ((Pi.single i 1 : Fin n → ℕ) j : ℤ) := by
  simp only [label, top, prefixSigns, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- All fundamental labels of type B, at any admissible parameter. -/
theorem realizable_fundamental (hn : 2 ≤ n) {K : Type} [Field K] [CharZero K]
    (D : Datum K (Fin n)) (h : D.A = (CartanMatrix.B n).transpose) (i : Fin n) :
    Realizable D (Pi.single i 1) := by
  let o := orbit h
  by_cases hi : i.val + 1 = n
  · refine ⟨o.letterModule D, o.basis D (top n),
      o.highest D (top n) _ (top_label i hi), (o.basis D).ne_zero _, ?_⟩
    change (o.weightBasis D).proj _ ((o.weightBasis D).basis (top n)) =
      (o.weightBasis D).basis (top n)
    rw [WeightBasis.proj_basis, ite_eq_left]
    exact funext (top_label i hi)
  have hdet : D.A.det ≠ 0 := by
    rw [h, Matrix.det_transpose]
    exact (DynkinType.B n hn).finiteCartan.det_pos.ne'
  exact o.realizable_pair D o hdet _ (top n) (prefixSigns i) (pair_label i (by omega))

end Spin

theorem DynkinType.realizable_fundamental_B {n k : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Realizable ((DynkinType.B n hn).quantumDatum k) (Pi.single i 1) :=
  Spin.realizable_fundamental hn ((DynkinType.B n hn).quantumDatum k) rfl i

namespace Weight

variable {n k : ℕ} {hn : 2 ≤ n} (a : Weight (.B n hn) k)

/-- Every type B alcove label is realized in a tensor product of spin modules. -/
theorem realizable_B : Realizable ((DynkinType.B n hn).quantumDatum k) a.val :=
  a.realizable_of_fundamental fun i _ => DynkinType.realizable_fundamental_B hn i

theorem highestVector_ne_zero_B : a.highestVector ≠ 0 := a.realizable_B.highestVector_ne_zero

theorem exists_simple_B :
    ∃ X : (DynkinType.B n hn).WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.realizable_B.simple

end Weight
end CatLib.WZW
