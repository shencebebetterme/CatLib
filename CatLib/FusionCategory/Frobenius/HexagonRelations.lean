/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:26:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualCommute
public import CatLib.FusionCategory.Frobenius.RankTwoConfiguration

/-! # Five-endpoint constraints on a triangle of crossing chords -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Hexagon
open ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type} [Group G]

def Central (x : G) := ∀ y, Commute x y

structure Five (a b c d e : G) : Prop where
  ac : Commute a c
  db : Commute d b
  be : Commute b e
  rel : Commute (a⁻¹*d*b⁻¹) (b*e⁻¹*c)

namespace Five
variable {a b c d e : G} (h : Five a b c d e)
include h

theorem middle (ha : Central a) (hc : Central c) : Commute d e := by
  have x : Commute (d*b⁻¹) (b*e⁻¹) := by
    simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using
      (((ha _).mul_left h.rel).mul_right (hc _).symm.inv_right)
  have z : Commute d (b*e⁻¹) := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      x.mul_left ((Commute.refl b).mul_right h.be.inv_right)
  exact Commute.inv_right_iff.mp (by
    simpa only [inv_mul_cancel_left] using h.db.inv_right.mul_right z)

theorem first (hd : Central d) (hb : Central b) : Commute a e := by
  have x : Commute a⁻¹ (b*e⁻¹*c) := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one,mul_inv_cancel] using
      (h.rel.mul_left (hb _)).mul_left (hd _).inv_left
  have y : Commute a⁻¹ (e⁻¹*c) := by
    simpa only [mul_assoc,inv_mul_cancel_left] using (hb _).symm.inv_right.mul_right x
  exact Commute.inv_inv_iff.mp (by
    simpa only [mul_inv_cancel_right] using y.mul_right h.ac.inv_left.inv_right)

theorem last (ha : Central a) (hd : Central d) : Commute b c := by
  have x : Commute b⁻¹ (b*e⁻¹*c) := by
    simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using
      (hd _).inv_left.mul_left ((ha _).mul_left h.rel)
  exact Commute.inv_left_iff.mp (by
    simpa only [inv_mul_cancel_left,mul_assoc,mul_inv_cancel_left] using
      h.be.inv_left.mul_right ((Commute.refl b⁻¹).mul_right x))

end Five

variable {I : Type*} {n : ℕ} {w : Fin n → I}

def loop (w : Fin n → I) (i j : ℕ) : stabilizer w :=
  if h : i ≤ j ∧ j ≤ n then
    (TwistProduct.disk (interval_twist n i (j-i) (by omega))).colored w else 1

theorem loop_val {i j : ℕ} (a : i ≤ j) (b : j ≤ n) :
    (loop w i j).val = twist (strand n) i (j-i) := by rw [loop,dite_eq_left ⟨a,b⟩]; rfl

theorem loop_mem {i j : ℕ} (a : i ≤ j) (b : j ≤ n) : loop w i j ∈ intervalGenerators w :=
  ⟨i,j-i,by omega,(loop_val a b).symm⟩

variable (f : stabilizer w →* G)

theorem apart {i j k l : ℕ} (a : i ≤ j) (b : j ≤ n) (c : k ≤ l) (d : l ≤ n)
    (ord : j ≤ k ∨ (i ≤ k ∧ l ≤ j)) :
    Commute (f (loop w i j)) (f (loop w k l)) := by
  apply Commute.map
  apply Subtype.ext
  rw [Subgroup.coe_mul,Subgroup.coe_mul,loop_val a b,loop_val c d]
  rcases ord with h|h
  · exact (Intervals.disjoint (strand_artin n) _ _ _ _ (by omega) (by omega)).eq
  exact (nested (strand_artin n) _ _ _ _ (by omega) h.1 (by omega)).eq

theorem five {i j k l m : ℕ} (ij : i < j) (jk : j < k) (kl : k < l) (lm : l < m)
    (mn : m ≤ n) : Five (f (loop w i k)) (f (loop w j l)) (f (loop w k m))
      (f (loop w i l)) (f (loop w j m)) := by
  refine ⟨apart f (by omega) (by omega) (by omega) mn (by omega),
    apart f (by omega) (by omega) (by omega) (by omega) (by omega),
    (apart f (by omega) mn (by omega) (by omega) (by omega)).symm,?_⟩
  have eq : Commute ((loop w i k)⁻¹ * loop w i l * (loop w j l)⁻¹ * loop w j k)
      (loop w j l * (loop w j m)⁻¹ * loop w k m * (loop w k l)⁻¹) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    repeat rw [loop_val (by omega) (by omega)]
    have e := residual_commute (strand_artin n) i (j-i) (k-j) (l-k) (m-l) (by omega)
    rw [show i+(j-i) = j by omega,show j-i+(k-j) = k-i by omega,
      show k-i+(l-k) = l-i by omega,show k-j+(l-k) = l-j by omega,
      show l-j+(m-l) = m-j by omega, show l-k+(m-l) = m-k by omega,
      show j+(k-j) = k by omega] at e
    exact e.eq
  have H := eq.map f
  simp only [map_mul,map_inv] at H
  have sb := (apart f (jk.trans kl).le (lm.le.trans mn) jk.le (kl.le.trans (lm.le.trans mn)) (by omega)).symm
  have se := (apart f (j := m) (i := j) (k := j) (l := k) (by omega) mn
    jk.le (by omega) (by omega)).symm
  have sc := apart f jk.le (by omega) (kl.trans lm).le mn (by omega)
  have st := apart f jk.le (by omega) kl.le (by omega) (by omega)
  have at' := apart f (ij.trans jk).le (by omega) kl.le (by omega) (by omega)
  have dt := apart f (ij.trans (jk.trans kl)).le (by omega) kl.le (by omega) (by omega)
  have bt := apart f (jk.trans kl).le (by omega) kl.le (by omega) (by omega)
  have s := ((sb.mul_right se.inv_right).mul_right sc).mul_right st.inv_right
  have t := (at'.inv_left.mul_left dt).mul_left bt.inv_left
  have res := H.mul_left s.inv_left
  rw [mul_inv_cancel_right] at res
  simpa only [inv_mul_cancel_right] using res.mul_right t

end CatLib.Frobenius.External.Hexagon
