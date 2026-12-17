/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:20:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairLaws
public import CatLib.FusionCategory.Frobenius.PentagonDiagram

/-! # The five-point relation for a moving packet

For consecutive cuts p,q the basic motions are the differences
of the twists from i to p and from i to q. Conjugation by a chord
crossing both of those twists involves only three such differences.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section
variable {G : Type} [Group G] {a b c d e : G}

def CyclicFive (a b c d e : G) : Prop :=
  Commute a c ∧ Commute b d ∧ Commute c e ∧ Commute d a ∧ Commute e b ∧
    Commute (d*b⁻¹*a⁻¹) (c*e⁻¹*a⁻¹)

theorem CyclicFive.rot (h : CyclicFive a b c d e) : CyclicFive b c d e a := by
  obtain ⟨ac,bd,ce,da,eb,r⟩ := h
  exact ⟨bd,ce,da,eb,ac,(Diagram.mk a b c d e ac bd ce da eb r).rotate_relation⟩

theorem CyclicFive.push (h : CyclicFive a b c d e) :
    a * (b*e⁻¹) * a⁻¹ = d * c * (b*e⁻¹) * d⁻¹ * c⁻¹ := by
  obtain ⟨ac,bd,ce,da,eb,r⟩ := h
  have s : d*b⁻¹*a⁻¹*(c*e⁻¹) = c*e⁻¹*a⁻¹*(d*b⁻¹) := by
    apply mul_right_cancel (b := a⁻¹)
    simpa only [mul_assoc] using r.eq
  have t := congrArg (fun x => b * x) s
  change b * (d*b⁻¹*a⁻¹*(c*e⁻¹)) = b * (c*e⁻¹*a⁻¹*(d*b⁻¹)) at t
  simp only [← mul_assoc] at t
  rw [bd.eq,mul_inv_cancel_right,da.inv_right.eq,mul_assoc b c,ce.inv_right.eq,
    ← mul_assoc b, mul_assoc (b*e⁻¹) c,ac.symm.inv_right.eq] at t
  apply mul_right_cancel (b := c*d)
  rw [show d*c*(b*e⁻¹)*d⁻¹*c⁻¹*(c*d) = d*c*(b*e⁻¹) by group,← eb.inv_left.eq]
  have u := congrArg (fun x => a*x*b) t
  simp only [mul_assoc, mul_inv_cancel_left,inv_mul_cancel, mul_one] at u ⊢
  rw [← mul_assoc b e⁻¹,← eb.inv_left.eq,mul_assoc e⁻¹] at u
  exact u.symm

theorem CyclicFive.ratios (h : CyclicFive a b c d e) (u w : G)
    (_ud : Commute u d) (uc : Commute u c) (ub : Commute u b) (ue : Commute u e)
    (wd : Commute w d) (_wc : Commute w c) (wb : Commute w b) (we : Commute w e)
    (uw : Commute u w) :
    a * (b*e⁻¹) * a⁻¹ =
      (d*u⁻¹)*(w*c⁻¹)⁻¹*(b*e⁻¹)*(d*u⁻¹)⁻¹*(w*c⁻¹) := by
  rw [h.push,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv]
  have t := (ub.mul_right ue.inv_right)
  have s := (wb.mul_right we.inv_right)
  have du : Commute u (c*w⁻¹*(b*e⁻¹)) := (uc.mul_right uw.inv_right).mul_right t
  have dw : Commute w (b*e⁻¹*d⁻¹) := s.mul_right wd.inv_right
  rw [show d*u⁻¹*(c*w⁻¹)*(b*e⁻¹)*(u*d⁻¹)*(w*c⁻¹) =
      d*(u⁻¹*(c*w⁻¹*(b*e⁻¹))*u)*d⁻¹*(w*c⁻¹) by group,
    du.inv_left.eq,inv_mul_cancel_right]
  rw [show d*(c*w⁻¹*(b*e⁻¹))*d⁻¹*(w*c⁻¹) =
      d*c*(w⁻¹*(b*e⁻¹*d⁻¹)*w)*c⁻¹ by group,
    dw.inv_left.eq,inv_mul_cancel_right]
  simp only [mul_assoc]

end

variable {n r : ℕ} {S : Finset ℕ} (ok : S ⊆ Finset.Icc 1 n)
local notation "T" => bothEnds (S := S) n r
include ok

theorem sorted_five {i j k l m : S} (a : i < j) (b : j < k) (c : k < l) (d : l < m) :
    CyclicFive (T i k) (T j l) (T k m) (T i l) (T j m) := by
  have h := five (r := r) ok a b c d
  have ja := a.trans b
  have kb := b.trans c
  have lc := c.trans d
  have il := ja.trans c
  have jm := kb.trans d
  have ac := separate (r := r) ok ja lc (.inl le_rfl)
  have bd := (separate (r := r) ok il kb (.inr ⟨a.le,le_rfl⟩)).symm
  have ce := (separate (r := r) ok jm lc (.inr ⟨b.le,le_rfl⟩)).symm
  have da := separate (r := r) ok il ja (.inr ⟨le_rfl,c.le⟩)
  have eb := separate (r := r) ok jm kb (.inr ⟨le_rfl,d.le⟩)
  simp only [both_lt ja,both_lt kb,both_lt lc,both_lt il,both_lt jm]
  refine ⟨ac,bd,ce,da,eb,Diagram.relation bd ce da ?_⟩
  have s := (separate (r := r) ok kb b (.inr ⟨le_rfl,c.le⟩)).symm
  have u := (separate (r := r) ok jm b (.inr ⟨le_rfl,lc.le⟩)).symm
  have v := separate (r := r) ok b lc (.inl le_rfl)
  have w := separate (r := r) ok b c (.inl le_rfl)
  have e := h.mul_left (((s.mul_right u.inv_right).mul_right v).mul_right w.inv_right).inv_left
  rw [mul_inv_cancel_right] at e
  have x := separate (r := r) ok ja c (.inl le_rfl)
  have y := separate (r := r) ok il c (.inr ⟨ja.le,le_rfl⟩)
  have z := separate (r := r) ok kb c (.inr ⟨b.le,le_rfl⟩)
  have t := e.mul_right ((x.inv_left.mul_left y).mul_left z.inv_left)
  rwa [inv_mul_cancel_right] at t

theorem circle_five {i j k l m : S} (h :
    (i < j ∧ j < k ∧ k < l ∧ l < m) ∨
    (j < k ∧ k < l ∧ l < m ∧ m < i) ∨
    (k < l ∧ l < m ∧ m < i ∧ i < j) ∨
    (l < m ∧ m < i ∧ i < j ∧ j < k)) :
    CyclicFive (T i k) (T j l) (T k m) (T i l) (T j m) := by
  have loop {x y z u v : S} (a : x < y) (b : y < z) (c : z < u) (d : u < v) :
      CyclicFive (T x z) (T y u) (T z v) (T u x) (T v y) := by
    rw [both_swap n r u x,both_swap n r v y]
    exact sorted_five ok a b c d
  rw [both_swap n r i l,both_swap n r j m]
  rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact loop a b c d
  · exact (loop a b c d).rot.rot.rot.rot
  · exact (loop a b c d).rot.rot.rot
  exact (loop a b c d).rot.rot

def Separated (i j k l : S) : Prop :=
  ¬ ((min i j < min k l ∧ min k l < max i j ∧ max i j < max k l) ∨
     (min k l < min i j ∧ min i j < max k l ∧ max k l < max i j))

theorem commute_of_separated {i j k l : S} (h : Separated i j k l) :
    Commute (T i j) (T k l) := by
  by_cases a : i = j
  · rw [a,both_self]; exact Commute.one_left _
  by_cases b : k = l
  · rw [b,both_self]; exact Commute.one_right _
  have u : min i j < max i j := by grind
  have v : min k l < max k l := by grind
  by_cases e : max i j ≤ min k l ∨ (min i j ≤ min k l ∧ max k l ≤ max i j)
  · exact separate ok u v e
  exact (separate ok v u (by unfold Separated at h; grind)).symm

theorem crossing_motion {x i y p q : S} (h :
    (x < i ∧ i < y ∧ y < p ∧ p < q) ∨
    (i < y ∧ y < p ∧ p < q ∧ q < x) ∨
    (y < p ∧ p < q ∧ q < x ∧ x < i) ∨
    (p < q ∧ q < x ∧ x < i ∧ i < y)) :
    T x y * (T i p * (T i q)⁻¹) * (T x y)⁻¹ =
      (T x p * (T x q)⁻¹) * (T y p * (T y q)⁻¹)⁻¹ * (T i p * (T i q)⁻¹) *
        (T x p * (T x q)⁻¹)⁻¹ * (T y p * (T y q)⁻¹) := by
  apply (circle_five ok h).ratios
  all_goals apply commute_of_separated ok
  all_goals unfold Separated; grind

end CatLib.Frobenius.External.Chord
