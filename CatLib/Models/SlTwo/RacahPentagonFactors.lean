/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:02:02 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFrame
public import CatLib.Models.SlTwo.RacahFundamental

/-! # The three fundamental matrices in the generator pentagon

The fundamental recoupling entries are signed square roots of ratios of
quantum integers. Ordering the bounds as in `Racah.frame` identifies their
numerators with the factors of the contiguous relation. At either wall of
the alcove we only evaluate entries for which the indicated paths exist.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

variable {k : ℕ}

/-- The sign of `F x c 1 e p z` is negative precisely in the lower-left
choice `p = e - 1` and `z = c - 1`. -/
def sign4 (e p c z : Weight k) : ℝ := if p < e ∧ z < c then -1 else 1

/-- The product `F a y 1 e p t * F b c 1 t y z` has the sign of `p - e`
for the down term and of `z - c` for the up term. -/
def sign23 (e p c z : Weight k) (down : Bool) : ℝ :=
  if (if down then p < e else z < c) then -1 else 1

/-- The numerator in the squared fundamental entry, before the factor
`qdim k b * qdim k d` is divided out. -/
def fundamentalNum (a b d x y : Weight k) : ℝ :=
  let n := (a.val+b.val+d.val+1)/2
  if x < d ↔ y < b then qNumber k (n-b.val) * qNumber k (n-d.val)
  else qNumber k (n-a.val) * qNumber k (n+1)

/-- The fundamental entry is the signed real square root determined by the two
adjacent pairs of weights `(x,d)` and `(b,y)`. -/
theorem one_signed_sqrt (hk : 1 ≤ k) {a b d x y : Weight k}
    (hab : (channels k).allows a b x) (hxd : (channels k).allows x ⟨1, by omega⟩ d)
    (hby : (channels k).allows b ⟨1, by omega⟩ y) (hay : (channels k).allows a y d) :
    racahF k a b ⟨1, by omega⟩ d x y =
      ((sign4 d x b y * Real.sqrt (fundamentalNum a b d x y / (qdim k b * qdim k d)) : ℝ) : ℂ) := by
  rw [racahF_one hk _ _ _ _ _ hab hxd hby hay]
  by_cases hx : x < d <;> by_cases hy : y < b <;>
    simp [fundamentalNum, sign4, fundamentalEntry, fundamentalDiagonal, fundamentalOff,
      hx, hy, qNumber_succ]

/-- The absolute-square numerator is nonnegative on the allowed rows. -/
theorem fundamentalNum_nonneg (hk : 1 ≤ k) {a b d x : Weight k} (y : Weight k)
    (hab : (channels k).allows a b x) (hxd : (channels k).allows x ⟨1, by omega⟩ d) :
    0 ≤ fundamentalNum a b d x y := by
  rw [allows_one_iff hk] at hxd
  rw [allows_iff, fusion_eq_one_iff] at hab
  unfold fundamentalNum
  dsimp only
  split <;> apply mul_nonneg <;> apply qNumber_nonneg <;> omega

private theorem reflect_succ (k : ℕ) (n : ℤ) :
    bracket k (k-n+1) = bracket k (n+1) := by
  rw [show (k:ℤ)-n+1 = k+2-(n+1) by omega, bracket_reflect]

private theorem reflect_sub (k : ℕ) (n : ℤ) :
    bracket k (k-n) = bracket k (n+2) := by
  rw [show (k:ℤ)-n = k+2-(n+2) by omega, bracket_reflect]

private theorem match_pair {a b : ℕ} {i j : ℤ} (ha : (a:ℤ) = i) (hb : (b:ℤ) = j) :
    qNumber k a * qNumber k b = bracket k i * bracket k j := by
  rw [← ha, ← hb, bracket_nat, bracket_nat]

private def integerNum (a b d x y : Weight k) : ℝ :=
  let n := ((a.val:ℤ)+b.val+d.val+1)/2
  if x < d ↔ y < b then bracket k (n-b.val) * bracket k (n-d.val)
  else bracket k (n-a.val) * bracket k (n+1)

private theorem integerNum_eq (hk : 1 ≤ k) {a b d x : Weight k} (y : Weight k)
    (hab : (channels k).allows a b x) (hxd : (channels k).allows x ⟨1, by omega⟩ d) :
    fundamentalNum a b d x y = integerNum a b d x y := by
  rw [allows_one_iff hk] at hxd
  rw [allows_iff, fusion_eq_one_iff] at hab
  unfold fundamentalNum integerNum
  dsimp only
  split <;> apply match_pair <;> omega

private theorem perimeter_even {a b x : Weight k} (h : (channels k).allows a b x) :
    ∃ n : ℤ, (a.val:ℤ) + b.val + x.val = n + n := by
  rw [allows_iff, fusion_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h.2.1
  exact ⟨n, by omega⟩

private theorem match_four {a b c d : ℤ} {i j r s : ℤ}
    (ha : a = i) (hb : b = j) (hc : c = r) (hd : d = s) :
    bracket k a * bracket k b * (bracket k c * bracket k d) =
      bracket k i * bracket k j * (bracket k r * bracket k s) := by
  rw [ha, hb, hc, hd]

variable {a b c e x p z t : Weight k}
  (hk : 1 ≤ k)
  (hab : (channels k).allows a b x) (hxc : (channels k).allows x c p)
  (hpe : (channels k).allows p ⟨1, by omega⟩ e) (hcz : (channels k).allows c ⟨1, by omega⟩ z)
  (hbz : (channels k).allows b z t) (hat : (channels k).allows a t e)

include hab hxc hpe hcz hbz hat

set_option maxHeartbeats 800000 in
/-- The single fundamental entry on the right side has squared numerator
`w.M k * w.T k` in the oriented frame. -/
theorem fourth_num :
    let w := frame k a b c e x p z t
    fundamentalNum x c e p z = w.M k * w.T k := by
  rw [allows_one_iff hk] at hpe hcz
  simp only [allows_iff, fusion_eq_one_iff, Nat.even_iff] at hab hxc hbz hat
  intro w
  by_cases hp : e.val < p.val <;> by_cases hz : c.val < z.val
  all_goals
    have hp' : (p.val < e.val) = (¬e.val < p.val) := propext (by omega)
    have hz' : (z.val < c.val) = (¬c.val < z.val) := propext (by omega)
    simp [fundamentalNum, w, frame, base, Frame.orient, Frame.M, Frame.T, Fin.lt_def, hp', hz',
      hp, hz, reflect_succ, reflect_sub]
  · rw [mul_comm]
    apply match_pair <;> omega
  · rw [mul_comm]
    apply match_pair <;> omega
  · apply match_pair <;> omega
  · apply match_pair <;> omega

/-- The fourth factor `F x c 1 e p z` in the generator pentagon. -/
theorem fourth_eq (hxz : (channels k).allows x z e) :
    let w := frame k a b c e x p z t
    racahF k x c ⟨1, by omega⟩ e p z =
      ((sign4 e p c z * Real.sqrt (w.M k * w.T k / (qdim k c * qdim k e)) : ℝ) : ℂ) := by
  rw [one_signed_sqrt hk hxc hpe hcz hxz, fourth_num hk hab hxc hpe hcz hbz hat]

variable {y : Weight k} (hbc : (channels k).allows b c y) (hay : (channels k).allows a y p)
  (hyt : (channels k).allows y ⟨1, by omega⟩ t) (down : Bool)
  (hdown : down ↔ (y < t ↔ (e < p ↔ c < z)))

include hbc hay hyt hdown

set_option maxHeartbeats 1100000 in
/-- The two squared numerators give `U * P` on the down neighbor and `V * Q`
on the up neighbor. The proof matches the four quantum integers, reflecting
an index `n` to `k + 2 - n` when it is measured from the upper wall. -/
theorem second_mul_third_num :
    let w := frame k a b c e x p z t
    fundamentalNum a y e p t * fundamentalNum b c t y z =
      if down then w.U k * w.P k else w.V k * w.Q k := by
  intro w
  rw [integerNum_eq hk t hay hpe, integerNum_eq hk z hbc hyt]
  obtain ⟨_, hA⟩ := perimeter_even hab
  obtain ⟨_, hB⟩ := perimeter_even hxc
  obtain ⟨_, hC⟩ := perimeter_even hbz
  obtain ⟨_, hD⟩ := perimeter_even hat
  clear hab hxc hbz hat hbc hay
  rw [allows_one_iff hk] at hpe hcz hyt
  have hp' : (p.val < e.val) = (¬e.val < p.val) := propext (by omega)
  have hz' : (z.val < c.val) = (¬c.val < z.val) := propext (by omega)
  have hy' : (t.val < y.val) = (¬y.val < t.val) := propext (by omega)
  rcases hpe.symm with gp | gp <;> rcases hcz with gz | gz <;> rcases hyt with gy | gy
  all_goals
    first | have hp : e.val < p.val := by omega | have hp : ¬ e.val < p.val := by omega
    first | have hz : c.val < z.val := by omega | have hz : ¬ c.val < z.val := by omega
    first | have hy : y.val < t.val := by omega | have hy : ¬ y.val < t.val := by omega
    simp [Fin.lt_def, hp, hz, hy] at hdown
    subst down
    simp [integerNum, w, frame, base, Frame.orient, Frame.U, Frame.P, Frame.V, Frame.Q,
      Fin.lt_def, hp', hz', hy', hp, hz, hy, reflect_succ, reflect_sub]
  · rw [show ∀ a b c d : ℝ, a*b*(c*d) = d*a*(c*b) by intros; ac_rfl]
    apply match_four <;> omega
  · rw [show ∀ a b c d : ℝ, a*b*(c*d) = a*c*(b*d) by intros; ac_rfl]
    apply match_four <;> omega
  · rw [show ∀ a b c d : ℝ, a*b*(c*d) = a*d*(b*c) by intros; ac_rfl]
    apply match_four <;> omega
  · rw [show ∀ a b c d : ℝ, a*b*(c*d) = c*a*(d*b) by intros; ac_rfl]
    apply match_four <;> omega
  · rw [show ∀ a b c d : ℝ, a*b*(c*d) = d*b*(c*a) by intros; ac_rfl]
    apply match_four <;> omega
  · rw [show ∀ a b c d : ℝ, a*b*(c*d) = b*c*(a*d) by intros; ac_rfl]
    apply match_four <;> omega
  · rw [show ∀ a b c d : ℝ, a*b*(c*d) = b*d*(a*c) by intros; ac_rfl]
    apply match_four <;> omega
  · rw [show ∀ a b c d : ℝ, a*b*(c*d) = c*b*(d*a) by intros; ac_rfl]
    apply match_four <;> omega

omit hab hxc hbz hat hbc hay in
/-- The signs of the two entries multiply to the sign of `p-e` on the down
neighbor and the sign of `z-c` on the up neighbor. -/
theorem second_mul_third_sign :
    sign4 e p y t * sign4 t y c z = sign23 e p c z down := by
  rw [allows_one_iff hk] at hpe hcz hyt
  have hp' : (p.val < e.val) = (¬e.val < p.val) := propext (by omega)
  have hz' : (z.val < c.val) = (¬c.val < z.val) := propext (by omega)
  have hy' : (t.val < y.val) = (¬y.val < t.val) := propext (by omega)
  by_cases hp : e.val < p.val <;> by_cases hz : c.val < z.val <;> by_cases hy : y.val < t.val <;>
    simp [Fin.lt_def, hp, hz, hy] at hdown <;> subst down <;>
      simp [sign4, sign23, Fin.lt_def, hp', hz', hy', hp, hz, hy]

/-- The two fundamental entries on the left of the generator pentagon multiply
to a single signed real square root with denominator `[y+1][c+1][e+1][t+1]`. -/
theorem second_mul_third_eq :
    let w := frame k a b c e x p z t
    racahF k a y ⟨1, by omega⟩ e p t * racahF k b c ⟨1, by omega⟩ t y z =
      ((sign23 e p c z down * Real.sqrt
        ((if down then w.U k * w.P k else w.V k * w.Q k) /
          (qdim k y * qdim k c * qdim k e * qdim k t)) : ℝ) : ℂ) := by
  have nonneg : 0 ≤ fundamentalNum a y e p t / (qdim k y * qdim k e) :=
    div_nonneg (fundamentalNum_nonneg hk t hay hpe) (mul_pos (qdim_pos k y) (qdim_pos k e)).le
  rw [one_signed_sqrt hk hay hpe hyt hat, one_signed_sqrt hk hbc hyt hcz hbz,
    ← Complex.ofReal_mul, mul_mul_mul_comm, second_mul_third_sign hk hpe hcz hyt down hdown,
    ← Real.sqrt_mul nonneg, div_mul_div_comm, second_mul_third_num hk hab hxc hpe hcz hbz hat hbc hay hyt down hdown,
    show qdim k y * qdim k e * (qdim k c * qdim k t) =
      qdim k y * qdim k c * qdim k e * qdim k t by ac_rfl]

end CatLib.SlTwo.Racah
