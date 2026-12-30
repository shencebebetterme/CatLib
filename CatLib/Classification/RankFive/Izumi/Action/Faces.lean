/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:18:38 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Legal

/-! # The four faces with three exceptional labels -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Coeff

def wave (n : ℕ) : ℂ := omega ^ (n % 3)

theorem value_phase (z : R) : value .six (phase z) = omega * value .six z := by
  unfold value phase
  dsimp
  rw [realPart_sub]
  have e : realPart .six (-z.2) = -realPart .six z.2 := by
    have z0 : Coeff.realPart .six 0 = 0 := by norm_num [Coeff.realPart,Coeff.ground]
    simpa [z0] using realPart_sub .six 0 z.2
  rw [e]
  linear_combination -realPart .six z.2 * omega_square

theorem value_rot (n : ℕ) (z : R) : value .six (rot n z) = wave n * value .six z := by
  have e : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases e with e|e|e <;> simp [wave,rot,e,value_phase,pow_two,mul_assoc]

theorem small {g : Label} (hg : g ≠ 3) : g.val < 3 := (by decide : ∀ g : Label, g ≠ 3 → g.val < 3) g hg
theorem thin_left {a : Label} (ha : a ≠ 3) (b c : Label) : rule .six a b c ≤ 1 := by
  unfold rule
  simp only [small ha,ite_true]
  split_ifs <;> decide
theorem thin_mid {b : Label} (hb : b ≠ 3) (a c : Label) : rule .six a b c ≤ 1 := by
  unfold rule
  simp only [small hb,ite_true]
  split_ifs <;> decide
theorem thin_right {c : Label} (hc : c ≠ 3) (a b : Label) : rule .six a b c ≤ 1 := by
  unfold rule
  simp only [(small hc).ne,ite_false]
  split_ifs <;> decide

theorem legal_gXX {g : Label} (h : g ≠ 3) (j k : Fin 6) :
    Legal g 3 3 3 3 3 0 j k 0 := by
  simp [Legal,rule,small h,Branch.mult]
theorem legal_XgX {g : Label} (h : g ≠ 3) (j l : Fin 6) :
    Legal 3 g 3 3 3 3 0 j 0 l := by
  simp [Legal,rule,small h,Branch.mult]
theorem legal_XXg {g : Label} (h : g ≠ 3) (i l : Fin 6) :
    Legal 3 3 g 3 3 3 i 0 0 l := by
  simp [Legal,rule,small h,Branch.mult]
theorem legal_XXXg {g : Label} (h : g ≠ 3) (i k : Fin 6) :
    Legal 3 3 3 g 3 3 i 0 k 0 := by
  simp [Legal,rule,(small h).ne,Branch.mult]

theorem face_gXX {g : Label} (h : g ≠ 3) (j k : Fin 6) :
    entry g 3 3 3 3 3 0 j k 0 = if j = k then wave (2*g.val*k.val) else 0 := by
  rw [value_entry (legal_gXX h j k)]
  simp [numerator,small h,Fin.val_inj]
  split <;> simp [value_rot]

theorem face_XgX {g : Label} (h : g ≠ 3) (j l : Fin 6) :
    entry 3 g 3 3 3 3 0 j 0 l = if j.val = translate l.val g.val then 1 else 0 := by
  rw [value_entry (legal_XgX h j l)]
  simp [numerator,small h]
  split <;> simp

theorem face_XXg {g : Label} (h : g ≠ 3) (i l : Fin 6) :
    entry 3 3 g 3 3 3 i 0 0 l =
     if i.val = translate l.val g.val then wave (g.val * (2*g.val+l.val)) else 0 := by
  rw [value_entry (legal_XXg h i l)]
  simp [numerator,small h]
  split <;> simp [value_rot]

def turn (i g k : ℕ) := wave (k*k + 2*i*(g+k)) *
  value .six (((24,0),0),((-24,0),0)) / 72

theorem face_XXXg {g : Label} (h : g ≠ 3) (i k : Fin 6) :
    entry 3 3 3 g 3 3 i 0 k 0 =
     if copy i = copy k then turn i.val g.val k.val else 0 := by
  rw [value_entry (legal_XXXg h i k)]
  simp [numerator,small h,copy]
  split <;> simp [value_rot,turn]

end CatLib.IzumiXu.Action
