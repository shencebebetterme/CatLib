/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:47:28 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Associator

/-! # External products of recoupling systems with multiplicities -/

@[expose] public section
namespace CatLib.FusionMultiplicity.Rules

variable {I J M N k : Type} [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]
    [Fintype I] [Fintype J] [Fintype M] [Fintype N] [Field k]

def prod (P : Rules I M) (Q : Rules J N) : Rules (I × J) (M × N) where
  unit := (P.unit,Q.unit)
  unitSlot := (P.unitSlot,Q.unitSlot)
  allows a b c i := P.allows a.1 b.1 c.1 i.1 && Q.allows a.2 b.2 c.2 i.2
  unit_left a c i := by
    simp [P.unit_left,Q.unit_left,Prod.ext_iff,Bool.and_assoc,Bool.and_left_comm]
  unit_right a c i := by
    simp [P.unit_right,Q.unit_right,Prod.ext_iff,Bool.and_assoc,Bool.and_left_comm]

def separate : Path (I × J) (M × N) ≃ Path I M × Path J N where
  toFun x := ((x.1.1,x.2.1.1,x.2.2.1),(x.1.2,x.2.1.2,x.2.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2.1,x.2.2.1),(x.1.2.2,x.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

set_option linter.unusedSectionVars false

private theorem split_sum {A B : Type} [Fintype A] [Fintype B] (f : A → k) (g : B → k) :
    (∑ z : A × B, f z.1*g z.2) = (∑ x,f x)*(∑ y,g y) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem split_pair (f g : Path I M → k) (h l : Path J N → k) :
    (∑ z, (f (separate z).1 * h (separate z).2) * (g (separate z).1 * l (separate z).2)) =
      (∑ x,f x*g x)*(∑ y,h y*l y) := by
  rw [← split_sum (fun x => f x*g x) (fun y => h y*l y),← Equiv.sum_comp separate]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {P : Rules I M} {Q : Rules J N}

theorem prod_left (a b c d : I × J) (x : Path (I × J) (M × N)) :
    (P.prod Q).leftValid a b c d x ↔
      P.leftValid a.1 b.1 c.1 d.1 (separate x).1 ∧ Q.leftValid a.2 b.2 c.2 d.2 (separate x).2 := by
  simp [leftValid,prod,separate,and_assoc,and_left_comm]

theorem prod_right (a b c d : I × J) (x : Path (I × J) (M × N)) :
    (P.prod Q).rightValid a b c d x ↔
      P.rightValid a.1 b.1 c.1 d.1 (separate x).1 ∧ Q.rightValid a.2 b.2 c.2 d.2 (separate x).2 := by
  simp [rightValid,prod,separate,and_assoc,and_left_comm,and_comm]

set_option maxHeartbeats 900000

def Recoupling.prod (A : P.Recoupling k) (B : Q.Recoupling k) : (P.prod Q).Recoupling k where
  F a b c d x y := A.F a.1 b.1 c.1 d.1 (separate x).1 (separate y).1 *
    B.F a.2 b.2 c.2 d.2 (separate x).2 (separate y).2
  G a b c d x y := A.G a.1 b.1 c.1 d.1 (separate x).1 (separate y).1 *
    B.G a.2 b.2 c.2 d.2 (separate x).2 (separate y).2
  supportF a b c d x y nz := by
    have ha := A.supportF _ _ _ _ _ _ (left_ne_zero_of_mul nz)
    have hb := B.supportF _ _ _ _ _ _ (right_ne_zero_of_mul nz)
    exact ⟨(prod_left ..).mpr ⟨ha.1,hb.1⟩,(prod_right ..).mpr ⟨ha.2,hb.2⟩⟩
  supportG a b c d x y nz := by
    have ha := A.supportG _ _ _ _ _ _ (left_ne_zero_of_mul nz)
    have hb := B.supportG _ _ _ _ _ _ (right_ne_zero_of_mul nz)
    exact ⟨(prod_left ..).mpr ⟨ha.1,hb.1⟩,(prod_right ..).mpr ⟨ha.2,hb.2⟩⟩
  rows a b c d x y := by
    rw [split_pair,A.rows,B.rows]
    simp only [prod_left,← separate.apply_eq_iff_eq (x:=x) (y:=y),Prod.ext_iff]
    split_ifs <;> simp_all
  columns a b c d x y := by
    rw [split_pair (fun z => A.G _ _ _ _ z (separate x).1) (fun z => A.F _ _ _ _ z (separate y).1)
      (fun z => B.G _ _ _ _ z (separate x).2) (fun z => B.F _ _ _ _ z (separate y).2),A.columns,B.columns]
    simp only [prod_right,← separate.apply_eq_iff_eq (x:=x) (y:=y),Prod.ext_iff]
    split_ifs <;> simp_all
  triangle a b d i h q := by
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
    change A.F _ P.unit _ _ (_,P.unitSlot,_) _ * B.F _ Q.unit _ _ (_,Q.unitSlot,_) _ = _
    rw [A.triangle _ _ _ _ f,B.triangle _ _ _ _ g]
    simp [separate,Rules.prod,Prod.ext_iff]
    split_ifs <;> simp_all
  pentagon a b c d e x p z t i j r l m n := by
    let re := (separate (I:=I) (J:=J) (M:=M) (N:=N)).symm
    rw [← Equiv.sum_comp re]
    have h := congrArg₂ (· * ·)
      (A.pentagon a.1 b.1 c.1 d.1 e.1 x.1 p.1 z.1 t.1 i.1 j.1 r.1 l.1 m.1 n.1)
      (B.pentagon a.2 b.2 c.2 d.2 e.2 x.2 p.2 z.2 t.2 i.2 j.2 r.2 l.2 m.2 n.2)
    simp_rw [← split_sum] at h
    refine Eq.trans ?_ (h.trans ?_)
    · repeat' (apply Finset.sum_congr rfl; intro _ _)
      simp only [separate,re,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
      ring
    · repeat' (apply Finset.sum_congr rfl; intro _ _)
      simp only [separate,Equiv.coe_fn_mk]
      ring

end CatLib.FusionMultiplicity.Rules
