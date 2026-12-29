/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:36:30 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Labels
public import CatLib.Models.Ising.Symbols

/-! # The small pointed Gauss sums in Ising conventions

The four metric forms on the cyclic group of order four carry odd eighth-root phases.
The five rows on the Klein group give even eighth-root phases, with
the trivial phase occurring twice.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed
open Ising
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem root_natCast (n : ℕ) [NeZero n] (m : ℕ) : (root (m : ZMod n) : ℂ) =
    Complex.exp (2 * Real.pi * Complex.I * m / n) := by
  change ZMod.stdAddChar (m : ZMod n) = _
  rw [← Int.cast_natCast,ZMod.stdAddChar_coe,Int.cast_natCast]

namespace Label

/-- The Gauss sum of the positive ribbon on the row. -/
def gauss (a : LowRankPointed.Label) : ℂ := ∑ x, (a.form.q x : ℂ)

private theorem root_eight (m : ℕ) : (root (m : ZMod 8) : ℂ) = (ζ ^ 2) ^ m := by
  rw [root_natCast,ζ,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem root_four (m : ℕ) : (root (m : ZMod 4) : ℂ) = (ζ ^ 4) ^ m := by
  rw [root_natCast,ζ,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem root_four_one : (root (1 : ZMod 4) : ℂ) = ζ ^ 4 := by
  simpa using root_four 1

private theorem root_four_two : (root (2 : ZMod 4) : ℂ) = -1 := by
  simpa [← pow_mul,ζ_pow_eight] using root_four 2

private theorem root_four_three : (root (3 : ZMod 4) : ℂ) = -(ζ ^ 4) := by
  have h := root_four 3
  rw [pow_succ _ 2,← pow_mul,show (4*2:ℕ) = 8 from rfl,ζ_pow_eight] at h
  simpa using h

/-- The two order-two rows have reciprocal phases. -/
theorem gauss_semion_mul : gauss ⟨.cyclicTwo,0⟩ * gauss ⟨.cyclicTwo,1⟩ = 2 := by
  let e : Fin 2 ≃ Shape.cyclicTwo.G := (ZMod.finEquiv 2).toEquiv.trans Multiplicative.ofAdd
  rw [gauss,gauss,← Equiv.sum_comp e,← Equiv.sum_comp e,Fin.sum_univ_two,Fin.sum_univ_two]
  change ((root (0:ZMod 4):ℂ) + (root (1:ZMod 4):ℂ)) *
    ((root (0:ZMod 4):ℂ) + (root (3:ZMod 4):ℂ)) = _
  rw [root_zero,Units.val_one,root_four_one,root_four_three]
  linear_combination -ζ_pow_eight

/-- The positive generator twist determines the order-four cyclic row. -/
theorem gauss_cyclicFour (i : Fin 4) :
    gauss ⟨.cyclicFour,i⟩ = 2 * (ζ ^ 2) ^ (2 * i.val + 1) := by
  let e : Fin 4 ≃ Shape.cyclicFour.G := (ZMod.finEquiv 4).toEquiv.trans Multiplicative.ofAdd
  let f (i : Fin 4) (j : Fin 4) :=
    (Shape.cyclicFour.representative ⟨i,0⟩).q (e j)
  have h : ∀ i, (f i 0,f i 1,f i 2,f i 3) =
      ((0:ZMod 8),((2*i.val+1:ℕ):ZMod 8),4,((2*i.val+1:ℕ):ZMod 8)) := by
    unfold f e
    decide +kernel
  rw [gauss,← Equiv.sum_comp e,Fin.sum_univ_four]
  change (root (f i 0):ℂ) + (root (f i 1):ℂ) + (root (f i 2):ℂ) + (root (f i 3):ℂ) = _
  obtain ⟨a,b,c,d⟩ := by simpa only [Prod.mk.injEq] using h i
  have r : (root (4:ZMod 8):ℂ) = -1 := by
    simpa [← pow_mul,ζ_pow_eight] using root_eight 4
  rw [a,b,c,d,root_zero,Units.val_one,r,root_eight]
  ring

/-- Exponents of the eighth root on toric code, three fermions,
semion squared, opposite semions and reverse semion squared. -/
def kleinIndex : Fin 5 → ℕ := ![0,4,2,0,6]

theorem gauss_kleinFour (i : Fin 5) :
    gauss ⟨.kleinFour,i⟩ = 2 * (ζ ^ 2) ^ kleinIndex i := by
  let e : Fin 4 ≃ Shape.kleinFour.G :=
    Equiv.ofBijective ![1,Klein.x,Klein.y,Klein.z] (by decide +kernel)
  let c := Shape.kleinRow i.val 0
  rw [gauss,← Equiv.sum_comp e,Fin.sum_univ_four]
  change (root (0:ZMod 4):ℂ) + (root c.1:ℂ) + (root c.2.1:ℂ) + (root c.2.2.1:ℂ) = _
  rw [root_zero,Units.val_one]
  unfold c kleinIndex
  fin_cases i <;>
    norm_num [Shape.kleinRow,root_four_one,root_four_two,root_four_three,← pow_mul,
      ζ_pow_eight] <;>
    first | ring1 | linear_combination -2 * ζ ^ 4 * ζ_pow_eight

end Label
end CatLib.LowRankPointed
