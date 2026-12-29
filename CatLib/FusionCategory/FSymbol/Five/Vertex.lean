/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:51:42 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Symbols

/-!
# Triangular normalization of multiplicity-free associators

A pair `(stuvxy,abc)` prescribes setting the six-index coefficient to
one by rescaling the vertex `a ⊗ b ← c`. An ordered list is checked
from the right. The new vertex has weight ±1 in the selected coefficient
and weight zero in all previously fixed coefficients.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Five
open CatLib
abbrev Gauge := Label → Label → Label → ℂˣ

def vertex (a b c : Label) : ℕ := a.val * 100 + b.val * 10 + c.val

def weight (v : ℕ) (a b c : Label) : ℤ := if vertex a b c = v then 1 else 0

def exponent (i v : ℕ) : ℤ :=
  let s := digit i 100000
  let t := digit i 10000
  let u := digit i 1000
  let a := digit i 100
  let x := digit i 10
  let y := digit i 1
  weight v s t x + weight v x u a + -weight v t u y + -weight v s y a

def atVertex (v : ℕ) (z : ℂˣ) : Gauge := fun a b c => z ^ weight v a b c

abbrev Plan := List (ℕ × ℕ)

def triangular : Plan → Bool
  | [] => true
  | (i,v) :: tail =>
    decide (1 < i ∧ (exponent i v = 1 ∨ exponent i v = -1) ∧
      ∀ s, vertex 0 s s ≠ v ∧ vertex s 0 s ≠ v) &&
      tail.all (fun p => decide (exponent p.1 v = 0)) && triangular tail

namespace Solution
variable {t : FusionTable 5} (P : Solution t)

def rescale (g : Gauge) (u : UnitalGauge 0 g) : Solution t where
  F := gauge g P.F
  supported := P.supported.gauge g
  pentagon := P.pentagon.gauge g
  normal := P.normal.gauge u
  inverse := by obtain ⟨G,h⟩ := P.inverse; exact ⟨_,h.gauge g⟩
  left_rule := P.left_rule
  right_rule := P.right_rule

theorem val_ne_rescale (g : Gauge) (u : UnitalGauge 0 g) {i : ℕ}
    (h : P.val i ≠ 0) : (P.rescale g u).val i ≠ 0 := by
  unfold val at h ⊢
  split_ifs at * <;> first | exact h | exact (gauge_apply_ne_zero_iff g P.F ..).mpr h

private theorem scale_val {v : ℕ} {z : ℂˣ} (u : UnitalGauge 0 (atVertex v z))
    {i : ℕ} (h : 1 < i) :
    (P.rescale _ u).val i = ↑(z ^ exponent i v) * P.val i := by
  simp only [val,ite_eq_right (by omega : i ≠ 0),ite_eq_right h.ne',Symbol.entry,rescale,
    gauge,atVertex,exponent,zpow_add,zpow_neg]

private theorem scale_fixed {v : ℕ} {z : ℂˣ} (u : UnitalGauge 0 (atVertex v z))
    {i : ℕ} (h : exponent i v = 0) : (P.rescale _ u).val i = P.val i := by
  match i with
  | 0 | 1 => rfl
  | n+2 => rw [P.scale_val u (by omega),h,zpow_zero,Units.val_one,one_mul]

private theorem scale_mul (g h : Gauge) (u : UnitalGauge 0 g) (v : UnitalGauge 0 h) :
    P.rescale (g * h) (u.mul v) = (P.rescale h v).rescale g u := by
  unfold rescale
  congr 1
  exact gauge_mul g h P.F

/-- Normalization does not require any choice of roots. -/
theorem normalize (plan : Plan) (check : triangular plan = true)
    (nz : ∀ p ∈ plan, P.val p.1 ≠ 0) :
    ∃ (g : Gauge) (u : UnitalGauge 0 g), ∀ p ∈ plan, (P.rescale g u).val p.1 = 1 := by
  induction plan with
  | nil => exact ⟨1,fun _ => ⟨rfl,rfl⟩,by simp⟩
  | cons p tail ih =>
    obtain ⟨i,v⟩ := p
    simp only [triangular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
    obtain ⟨⟨⟨hi,sign,unit⟩,fixed⟩,valid⟩ := check
    obtain ⟨g,u,base⟩ := ih valid (fun p h => nz p (List.mem_cons_of_mem _ h))
    let Q := P.rescale g u
    have ne : Q.val i ≠ 0 := P.val_ne_rescale g u (nz (i,v) (by simp))
    let b := Units.mk0 (Q.val i) ne
    obtain ⟨z,hz⟩ : ∃ z : ℂˣ, z ^ exponent i v = b⁻¹ := by
      rcases sign with e|e
      · exact ⟨b⁻¹,by rw [e,zpow_one]⟩
      · exact ⟨b,by rw [e,zpow_neg,zpow_one]⟩
    have uz : UnitalGauge 0 (atVertex v z) := by
      intro s
      simp [atVertex,weight,(unit s).1,(unit s).2]
    refine ⟨atVertex v z * g,uz.mul u,?_⟩
    rw [P.scale_mul _ _ uz u]
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · change (Q.rescale _ uz).val i = 1
      rw [Q.scale_val uz hi,hz]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) (inv_mul_cancel b)
    · rw [Q.scale_fixed uz (fixed p h)]
      exact base p h

end Solution
end FSymbol.Five
