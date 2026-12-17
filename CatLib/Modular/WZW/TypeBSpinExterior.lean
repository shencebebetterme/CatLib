/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:49:46 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBSpinProbe
public import CatLib.Modular.WZW.TypeBColumnPosition
public import Mathlib.Algebra.BigOperators.Fin

/-! # The spin probe on the odd orthogonal exterior labels

At column s, the product of half-letter sums omits exactly factor s.
This form also applies when one of the factors vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => B n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Fin (n+1)

theorem halfLetter_exterior (s : J) (i : Fin n) :
    halfLetter hn k (exterior hn hk s.val).val i +
      (halfLetter hn k (exterior hn hk s.val).val i)⁻¹ =
      (missingCos hn k (s.succAbove i) : ℂ) := by
  have p : position hn (exterior hn hk s.val).val i =
      ((2*(n-(s.succAbove i).val)+1 : ℕ) : ℤ) := by
    rw [position_exterior hn hk s.val (by omega)]
    simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> omega
  let x := (↑(2*(n-(s.succAbove i).val)+1 : ℕ) * Real.pi / ↑(2*(κ)) : ℝ)
  have h : halfLetter hn k (exterior hn hk s.val).val i = Complex.exp ((x : ℂ) * Complex.I) := by
    rw [halfLetter,p]
    congr 1
    unfold x
    push_cast
    simp only [← div_div]
    ring
  rw [h,missingCos,Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos,
    neg_mul,Complex.exp_neg]
  change _ = (↑(2 : ℝ) : ℂ) * ((Complex.exp ((x : ℂ) * Complex.I) +
    (Complex.exp ((x : ℂ) * Complex.I))⁻¹) / 2)
  push_cast
  ring

theorem spin_probe_exterior (s : J) :
    (T).probeValue k (spin hn (show 1 ≤ k by omega)).integrableModule
      (exterior hn hk s.val).val = ∏ i ∈ Finset.univ.erase s, (missingCos hn k i : ℂ) := by
  rw [spin_probe, Fin.univ_succAbove n s,erase_cons,prod_map,Fin.coe_succAboveEmb]
  exact prod_congr rfl fun i _ => halfLetter_exterior hn hk s i

end CatLib.WZW.TypeB
