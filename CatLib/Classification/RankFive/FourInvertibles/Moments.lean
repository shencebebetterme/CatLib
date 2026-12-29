/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:37:42 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Joint

/-! # The normalized exceptional-column calculation

A discriminant denominator and a second twist moment determine the
two real coefficients. The only additional input at multiplier two is
a disjoint signed copy in the same twist-fixed subspace.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.FourInvertibles
open CongruenceProjection QuadraticCharacter
open scoped MatrixGroups InnerProductSpace
set_option maxHeartbeats 650000

theorem real_root {a : ℕ} {x : ℂ} (sq : x^2 = 16*((a:ℂ)^2+1)) :
    ∃ t : ℝ, x = t ∧ t^2 = 16*((a:ℝ)^2+1) := by
  let r := Real.sqrt (16*((a:ℝ)^2+1))
  have s : r^2 = 16*((a:ℝ)^2+1) := Real.sq_sqrt (by positivity)
  have sf : (r:ℂ)^2 = 16*((a:ℂ)^2+1) := by exact_mod_cast s
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans sf.symm) with e|e
  · exact ⟨r,e,s⟩
  exact ⟨-r, by rw [Complex.ofReal_neg,e],by rw [neg_sq,s]⟩

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {L : Type*} [Fintype L] {θ : L → ℂ} {S : L → L → ℂ}
    (M : CongruenceMatrices (N := N) θ S)
local notation "A" => M.action (inversion (ZMod N))
local notation "B" => M.action (upper 2)

theorem moment_restriction {a b : ℕ} (ha : 0 < a) (hb : b = 2 ∨ b = 4)
    {i j : L} (ij : i ≠ j) (ti : (θ i)⁻¹ = 1) (tj : (θ j)⁻¹ = 1)
    (symm : ∀ g h, S g h = S h g) {d : ℕ} (dp : 1 < d)
    (three : a = 3 → 40 ≤ fundamentalDiscriminant d)
    (four : a = 4 → 17 ≤ fundamentalDiscriminant d)
    {x : ℂ} (square : x^2 = 16*((a:ℂ)^2+1))
    (quad : χ.IsQuadratic) (even : χ.Even) (dvd : fundamentalDiscriminant d ∣ χ.conductor)
    (fixed : ∀ k l, (θ k)⁻¹ = 1 → (θ l)⁻¹ = 1 → ∀ f : L → ℤ,
      (∀ t, (S k t - S l t)*x = f t) →
        UpperType M.action χ 1 (basisVector k - basisVector l))
    (J : L → ℤ) (row : ∀ k, (S i k - S j k)*x = J k)
    (ji : J i = -a) (jj : J j = a)
    {ν : ℂ} (sign : ν.re ≤ 1)
    (moment : ∑ k, (θ k)⁻¹ ^ 2 * (J k : ℂ)^2 = (4*ν - 2*a*b)*x)
    (lift : a = 2 → b = 2 → ∃ k l s, SignedContrast S i j k l s ∧
      (θ k)⁻¹ = 1 ∧ (θ l)⁻¹ = 1) :
    a = 1 := by
  obtain ⟨t,xt,st⟩ := real_root square
  have tn : t ≠ 0 := by intro h; rw [h] at st; nlinarith
  have xn : x ≠ 0 := by rw [xt]; exact_mod_cast tn
  let v := basisVector i - basisVector j
  have hv := fixed i j ti tj J row
  have first : t*(inner ℂ v (A v)).re = -2*a := by
    change t * (inner ℂ (basisVector i-basisVector j)
      (A (basisVector i-basisVector j))).re = _
    have e : inner ℂ v (A v) * x = -2*a := by
      unfold v
      rw [M.cross,sub_mul,row,row,ji,jj]
      push_cast
      ring
    rw [xt] at e
    have k := congrArg Complex.re e
    norm_num [Complex.mul_re] at k
    simpa only [mul_comm,v,mul_neg,neg_mul] using k
  have second : 2*(a:ℝ)*b-4 ≤ -t*(inner ℂ (B (A v)) (A v)).re := by
    have e := (M.moment_difference i j x J row).trans moment
    change inner ℂ (B (A v)) (A v) * ((‖x‖^2 : ℝ) : ℂ) = _ at e
    rw [xt,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,sq,← mul_assoc] at e
    have c := congrArg Complex.re (mul_right_cancel₀ (xt ▸ xn) e)
    norm_num [Complex.mul_re] at c
    linarith
  have level := Nat.le_of_dvd (Nat.pos_of_ne_zero χ.conductor_ne_zero) dvd
  have ne : 1 < χ.conductor := by
    unfold fundamentalDiscriminant at level
    split at level <;> omega
  have nv := norm_difference ij
  have blo : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  rcases constrain hv quad even ne nv ha blo st first second
      (fun h => (three h).trans level) (fun h => (four h).trans level) with h | ⟨h,lt⟩
  · exact h
  have two : b = 2 := hb.resolve_right (fun e => by norm_num [e] at lt)
  obtain ⟨k,l,s,copy,tk,tl⟩ := lift h two
  obtain ⟨orth,vw,wv,ww,rot⟩ := copy.pair M symm xn row
  have hw := fixed k l tk tl (fun r => s r * J r) (copy.row row)
  rw [h] at st first second
  rw [two] at second
  norm_num at st first second
  exact False.elim (forbid hv quad even ne nv hw (norm_difference copy.kl)
    orth vw wv ww rot st first (by rw [neg_mul];exact second))

end CatLib.RankFive.FourInvertibles
