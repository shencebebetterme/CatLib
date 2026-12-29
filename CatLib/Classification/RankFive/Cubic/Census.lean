/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:39:01 +08:00
-/
module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! # Finite arithmetic in the rank-five cubic case

For the complementary codegrees r and t put ℓ = lcm(r,t) and
z = ℓ(1 - 1/r - 1/t). Normalize the dimension by ℓ and write a,n
for the trace and norm after normalization. The middle coefficient
is zn. The discriminant and the Gram determinant constrain the shortest
projected integer in the cubic field.

This version of Palcoux, *Grothendieck rings of complex fusion categories,
rank 5*, §13, uses integer inequalities and kernel evaluation only.
-/

@[expose] public section
namespace CatLib.RankFive.Cubic.Census

def mass (r t : ℕ) : ℕ := Nat.lcm r t - Nat.lcm r t / r - Nat.lcm r t / t

def cap (r t : ℕ) : ℕ :=
  if (r = 3 ∧ (t = 6 ∨ t = 9)) ∨ (r = 5 ∧ t = 5) ∨ 2*Nat.lcm r t ≤ 3*mass r t then 340
  else if (r = 3 ∧ t = 4) ∨ 5*Nat.lcm r t ≤ 8*mass r t then 1100 else 4700

def gap (ℓ z : ℕ) : ℕ := 7*z^2 - ℓ^2

def nMax (ℓ z H : ℕ) : ℕ := (21*H^2) / (ℓ * gap ℓ z * H - 21*z*ℓ^2)

def aMin (ℓ z n : ℕ) : ℕ := (n * gap ℓ z + 20) / 21

def aMax (ℓ z H n : ℕ) : ℕ := min ((H^2 + n*z*ℓ^2) / (H*ℓ)) (z^2*n/3)

def disc (a b n : ℕ) : ℕ :=
  a^2*b^2 + 18*a*b*n - (4*b^3 + 27*n^2 + 4*a^3*n)

def nine (r t ℓ z n a : ℕ) : Prop :=
  36 < a*ℓ ∧ 9*z^2*n ≤ ℓ^2*n + 27*a ∧
  (r = 3 → t = 4 → 21*z^2*n ≤ ℓ^2*n + 63*a ∨ a*ℓ*360 ≤ 360^2 + n*z*ℓ^2)

instance (r t ℓ z n a : ℕ) : Decidable (nine r t ℓ z n a) := by
  unfold nine
  infer_instance

private def shortest (r t ℓ z n a δ m : ℕ) : Bool :=
  decide ((m = 7 ∨ m = 9 ∨ 12 < m) → m^2 ∣ ℓ^3*n → m ∣ δ →
    m ∣ (a^2 - 3*z*n) → (m = 9 → nine r t ℓ z n a) →
    r = 7 ∧ t = 7 ∧ n = 1 ∧ a = 6 ∧ m = 7)

private def traceCase (r t ℓ z n a : ℕ) : Bool :=
  if n ∣ a^3 then
    let Δ := disc a (z*n) n
    let δ := Nat.sqrt Δ
    if 0 < Δ ∧ δ^2 = Δ then
      (List.range (Nat.sqrt (ℓ^3*n) + 1)).all (shortest r t ℓ z n a δ)
    else true
  else true

private def normCase (r t ℓ z H n : ℕ) : Bool :=
  (List.range (aMax ℓ z H n + 1 - aMin ℓ z n)).all fun j =>
    traceCase r t ℓ z n (j + aMin ℓ z n)

private def pair (r t : ℕ) : Bool :=
  if 3 ≤ r ∧ r ≤ t ∧ ¬ (r = 3 ∧ t = 3) ∧ ¬ (r = 4 ∧ t = 4) ∧ Nat.lcm r t ≤ 112 then
    let ℓ := Nat.lcm r t
    let z := mass r t
    let H := cap r t
    (List.range (nMax ℓ z H)).all fun i => normCase r t ℓ z H (i+1)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked :
    (List.range 113).all (fun r => (List.range 113).all (pair r)) = true := by
  decide +kernel


/-- Exact census after imposing the norm, trace and discriminant bounds. -/
theorem exhaust {r t ℓ z n a δ m : ℕ}
    (lo : 3 ≤ r) (ord : r ≤ t) (ex₃ : ¬ (r = 3 ∧ t = 3)) (ex₄ : ¬ (r = 4 ∧ t = 4))
    (period : ℓ = Nat.lcm r t) (weight : z = mass r t) (bound : ℓ ≤ 112)
    (np : 0 < n) (nb : n ≤ nMax ℓ z (cap r t))
    (low : aMin ℓ z n ≤ a) (high : a ≤ aMax ℓ z (cap r t) n)
    (dn : n ∣ a^3) (dp : 0 < δ) (square : δ^2 = disc a (z*n) n)
    (gapm : m = 7 ∨ m = 9 ∨ 12 < m) (gram : m^2 ∣ ℓ^3*n)
    (dm : m ∣ δ) (sm : m ∣ (a^2 - 3*z*n)) (nm : m = 9 → nine r t ℓ z n a) :
    r = 7 ∧ t = 7 ∧ n = 1 ∧ a = 6 ∧ m = 7 := by
  subst ℓ z
  have tp : 0 < t := by omega
  have lp := Nat.lcm_pos (show 0 < r by omega) tp
  have tb := Nat.le_of_dvd lp (Nat.dvd_lcm_right r t)
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked r
    (List.mem_range.mpr (by omega))) t (List.mem_range.mpr (by omega))
  rw [pair,ite_eq_left ⟨lo,ord,ex₃,ex₄,bound⟩] at h
  have u := List.all_eq_true.mp h (n-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel np,normCase] at u
  have v := List.all_eq_true.mp u (a-aMin (Nat.lcm r t) (mass r t) n)
    (List.mem_range.mpr (by omega))
  have pos : 0 < disc a (mass r t * n) n := by rw [← square]; positivity
  rw [Nat.sub_add_cancel low,traceCase,ite_eq_left dn] at v
  dsimp only at v
  rw [ite_eq_left ⟨pos,by rw [← square,Nat.sqrt_eq']⟩,← square,Nat.sqrt_eq'] at v
  have ml : m ≤ Nat.sqrt (Nat.lcm r t ^ 3 * n) :=
    Nat.le_sqrt'.mpr (Nat.le_of_dvd (by positivity) gram)
  have out := List.all_eq_true.mp v m (List.mem_range.mpr (by omega))
  unfold shortest at out
  exact of_decide_eq_true out gapm gram dm sm nm

end CatLib.RankFive.Cubic.Census
