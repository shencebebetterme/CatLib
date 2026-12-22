/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:34:27 +08:00
-/
module

public import CatLib.FusionRing.Table.BasedRing

/-! # Recovering the G₂ level-three table from multiplication by the vector label -/

@[expose] public section
namespace CatLib.WZW.ExceptionalThree
open Matrix Finset
set_option maxHeartbeats 1200000
abbrev I := Fin 6

def table : FusionTable 6 := ![
    !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1],
    !![0,1,0,0,0,0; 1,1,1,0,1,0; 0,1,1,1,1,1; 0,0,1,1,0,1; 0,1,1,0,0,1; 0,0,1,1,1,1],
    !![0,0,1,0,0,0; 0,1,1,1,1,1; 1,1,2,1,1,2; 0,1,1,1,1,1; 0,1,1,1,1,1; 0,1,2,1,1,1],
    !![0,0,0,1,0,0; 0,0,1,1,0,1; 0,1,1,1,1,1; 1,1,1,1,0,0; 0,0,1,0,1,1; 0,1,1,0,1,1],
    !![0,0,0,0,1,0; 0,1,1,0,0,1; 0,1,1,1,1,1; 0,0,1,0,1,1; 1,0,1,1,1,0; 0,1,1,1,0,1],
    !![0,0,0,0,0,1; 0,0,1,1,1,1; 0,1,2,1,1,1; 0,1,1,0,1,1; 0,1,1,1,0,1; 1,1,1,1,1,1]]

theorem laws : table.Laws 0 id := by decide +kernel

def powers : Matrix I I ℤ :=
  !![1,0,1,1,4,10; 0,1,1,4,10,35; 0,0,1,3,12,45; 0,0,0,1,6,26;
    0,0,1,2,9,30; 0,0,0,2,8,35]

def inverse : Matrix I I ℤ :=
  !![7,0,-7,0,0,7; 0,7,1,25,-8,-20; 0,0,37,15,-30,-33; 0,0,-2,-15,2,12;
    0,0,-17,-5,17,11; 0,0,4,2,-4,-3]

private theorem generated (D : Matrix I I ℤ)
    (h : table.regular 1 * D = D * table.regular 1) (z : ∀ i, D i 0 = 0) : D = 0 := by
  let V := table.regular 1
  have next : ∀ j : Fin 5, powers.col j.succ = V *ᵥ powers.col j.castSucc := by
    change ∀ j : Fin 5, powers.col j.succ = table.regular 1 *ᵥ powers.col j.castSucc
    decide +kernel
  have zero (j : I) : D *ᵥ powers.col j = 0 := by
    induction j using Fin.induction with
    | zero =>
      rw [show powers.col 0 = Pi.single (0:I) (1:ℤ) by decide +kernel]
      ext i
      simp [mulVec,dotProduct,Pi.single_apply,z]
    | succ j ih =>
      rw [next,mulVec_mulVec,show D * V = V * D from h.symm,← mulVec_mulVec,ih,mulVec_zero]
  have zp : D * powers = 0 := by
    ext i j
    exact congrFun (zero j) i
  have inv : powers * inverse = (7:ℤ) • (1 : Matrix I I ℤ) := by decide +kernel
  have e := congrArg (· * inverse) zp
  rw [Matrix.mul_assoc,inv,Matrix.mul_smul,Matrix.mul_one,Matrix.zero_mul] at e
  ext i j
  have t := congrArg (fun M : Matrix I I ℤ => M i j) e
  simp at t
  exact t

def right (t : FusionTable 6) (j : I) : Matrix I I ℤ := fun k i => t i j k

theorem unique (t : FusionTable 6) {d : I → I} (l : t.Laws 0 d)
    (h : ∀ i j, t 1 i j = table 1 i j) : t = table := by
  have reg : t.regular 1 = table.regular 1 := by ext; simp [FusionTable.regular,h]
  have comm (r : FusionTable 6) {a : I → I} (u : r.Laws 0 a) (j : I) :
      r.regular 1 * right r j = right r j * r.regular 1 := by
    ext k i
    simp only [Matrix.mul_apply,FusionTable.regular,right]
    have g := u.2.2.2.2.2 1 i j k
    simp_rw [mul_comm (r 1 i _),mul_comm (r i j _)] at g
    exact_mod_cast g.symm
  funext i j k
  have q := comm t l j
  rw [reg] at q
  have z := generated (right t j - right table j)
    (by rw [mul_sub,sub_mul,q,comm table laws])
    (fun k => by simp [right,l.leftUnit,laws.leftUnit])
  have r := congrArg (fun M : Matrix I I ℤ => M k i) z
  simpa [right,sub_eq_zero] using r

end CatLib.WZW.ExceptionalThree
