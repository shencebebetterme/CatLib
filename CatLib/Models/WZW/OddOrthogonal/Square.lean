/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:35:39 +08:00
-/
module

public import CatLib.Models.SlTwo.SixReverse
public import CatLib.Models.WZW.OddOrthogonal.Ising

/-! # The square of the diagonal class with the SU(2) level-two generator -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open CategoryTheory FusionCenter SlTwo.SU2 Fermionic
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem rank_one_square :
    2 • Witt.classOf (wittModel 6) = 9 • Witt.classOf Ising.model := by
  let := SimpleClass.fintype ℂ (SlTwo.SU2 6)
  obtain ⟨i,h⟩ := Six.double
  obtain ⟨U,u,e⟩ := representatives i.val
  obtain ⟨V,v,f⟩ := representatives 9
  have a := double_charge (X:=wittModel 6) (standard_positive 6) u (h.trans e.symm)
  rw [Six.charge] at a
  exact (h.trans e.symm).trans (((charge_injective u v).mpr a.symm).trans f)

/-- In rank one the sole simple root is short. The normalized A₁ level is six. -/
def oddOrthogonal (n : ℕ) (_hn : 0 < n) : WittGroup ℂ :=
  if h : 2 ≤ n then quantumClass (.B n h) (2*n+1) else Witt.classOf (wittModel 6)

theorem square (n : ℕ) (h : 0 < n) :
    2 • oddOrthogonal n h = ((2*n+1)^2 : ℕ) • Witt.classOf Ising.model := by
  unfold oddOrthogonal
  split
  · exact witt_square ‹_›
  have : n = 1 := by omega
  subst n
  exact rank_one_square

def isingPower (n : ℕ) : ℕ := if n%4 = 0 ∨ n%4 = 3 then 11 else 3

theorem power_mod (n : ℕ) : (2*n+1)^2 ≡ isingPower n * 3 [MOD 16] := by
  have t : ∀ i : Fin 16, (2*i.val+1)^2 ≡ isingPower i.val * 3 [MOD 16] := by decide
  have r : n ≡ n%16 [MOD 16] := by simp [Nat.ModEq]
  have e := t ⟨n%16,Nat.mod_lt _ (by decide)⟩
  change (2*(n%16)+1)^2 ≡ isingPower (n%16) * 3 [MOD 16] at e
  rw [show isingPower (n%16) = isingPower n by
    simp [isingPower,Nat.mod_mod_of_dvd n (by decide : 4 ∣ 16)]] at e
  exact (((r.mul_left 2).add_right 1).pow 2).trans e

/-- Equation (6.23) in the conventions of Ng, Rowell, Wang and Zhang. -/
theorem equation_623 (n : ℕ) (h : 0 < n) :
    2 • oddOrthogonal n h = isingPower n • Witt.classOf (wittModel 2) := by
  have red (m : ℕ) : m • Witt.classOf Ising.model = (m%16) • Witt.classOf Ising.model := by
    conv => lhs; rw [← Nat.mod_add_div m 16]
    rw [add_smul,mul_comm 16,mul_smul,period,smul_zero,add_zero]
  rw [square,ising_generator,← mul_smul,red,red (isingPower n * 3),
    show (2*n+1)^2%16 = (isingPower n * 3)%16 from power_mod n]

theorem order_32 (n : ℕ) (h : 0 < n) :
    addOrderOf (oddOrthogonal n h) = 32 :=
  root_order (show Odd (2*n+1) from ⟨_,rfl⟩).pow (square n h)

end CatLib.WZW.TypeB
