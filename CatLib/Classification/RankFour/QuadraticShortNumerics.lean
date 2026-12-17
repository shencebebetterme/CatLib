/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:46:57 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticShortNumericsTable

/-! # Excluding a short quadratic pair of signed codegrees

The complementary signed codegrees have trace `T` and product `L`.
The signed and ordinary dimension ratio determines the conjugate roots
`u` and `k/u`. The degree-two d-number divisibilities bound both pairs
of parameters. Rational lower bounds for their moment contribution
then contradict the categorical estimate whenever the dimension is
at least one thousand.
-/
@[expose] public section
namespace CatLib.RankFour
open QuadraticShort

private theorem root_bracket (k z : ℕ) (u : ℝ) (hk : 1 ≤ k) (ku : (k:ℝ)<u)
    (trace : u+(k:ℝ)/u=z) :
    (rootLower k z:ℝ) ≤ u ∧ u ≤ (rootLower k z:ℝ)+1/200 := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have up : 0 < u := by linarith
  have quotient : (k:ℝ)/u < 1 := (div_lt_one up).mpr ku
  have plus : 0 < 2*u-z := by linarith only [trace,ku,k1,quotient]
  have quad := congrArg (· * u) trace
  rw [add_mul,div_mul_cancel₀ _ up.ne'] at quad
  have sq : (2*u-z)^2 = (z:ℝ)^2-4*k := by nlinarith only [quad]
  have kz : 4*k ≤ z^2 := by exact_mod_cast (show (4:ℝ)*k ≤ (z:ℝ)^2 by nlinarith only [sq,sq_nonneg (2*u-z)])
  let v := 10000*(z^2-4*k)
  let a := Nat.sqrt v
  have va : (v:ℝ) = (100*(2*u-z))^2 := by
    dsimp only [v]
    push_cast [Nat.cast_sub kz]
    rw [mul_pow,sq]
    ring
  have lo : (a:ℝ)^2 ≤ (v:ℝ) := by exact_mod_cast Nat.sqrt_le' v
  have hi : (v:ℝ) ≤ ((a:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' v).le
  rw [va] at lo hi
  have p : 0 ≤ 100*(2*u-z) := by positivity
  have one := (sq_le_sq₀ (Nat.cast_nonneg a) p).mp lo
  have two := (sq_le_sq₀ p (by positivity : (0:ℝ) ≤ a+1)).mp hi
  change ((↑(rootLower k z):ℝ) ≤ u) ∧ _
  unfold rootLower
  push_cast
  change (100*z+(a:ℝ))/200 ≤ u ∧ u ≤ (100*z+(a:ℝ))/200+1/200
  constructor <;> linarith only [one,two]

private theorem budget_bound {E x : ℝ} (ep : 0<E) (xpos : 0≤x) (ex : 1/E ≤ x) :
    (1+Real.sqrt (3*(E-1)))/E ≤ x+Real.sqrt (3*x) := by
  rw [add_div]
  refine add_le_add ex ((div_le_iff₀ ep).mpr ?_)
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) ep.le,?_⟩
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) xpos)]
  have h := (div_le_iff₀ ep).mp ex
  nlinarith only [mul_le_mul_of_nonneg_right h ep.le]

/-- The signed short-pair branch of the quadratic classification. The
integer parameters are the trace and norm of the complementary signed
codegrees and of the dimension quotient. -/
theorem quadratic_short_signed_exclusion (L T k z : ℕ) (D E e u U V : ℝ)
    (tpos : 0<T) (tl : T<L) (short : L<100) (disc : 4*L<T^2)
    (dnum : L∣T^2) (nonsquare : ¬IsSquare (T^2-4*L))
    (kn : 1≤k) (zn : k+2≤z) (field : IsSquare ((T^2-4*L)*(z^2-4*k)))
    (five : k=1 → z=3 → 5∣T) (large : 1000≤D)
    (ku : (k:ℝ)<u) (ue : u<e) (ordered : e≤E)
    (trace : u+(k:ℝ)/u=z) (ratio : u*E=k*D)
    (mass : 1/e+1/E=1-(T:ℝ)/L)
    (ordinary : (u/e)^2+(1-(1/D+u/e))^2/2≤U)
    (signed : (1/e)^2+((T:ℝ)/L)^2-2/L≤V)
    (moment : E*(U+V-1)≤1+Real.sqrt (3*(E-1))) : False := by
  have s : Short L T := ⟨tpos,tl,disc,dnum,nonsquare⟩
  obtain ⟨tenth,chart⟩ := QuadraticShort.checked s short
  have lp : (0:ℝ)<L := by exact_mod_cast (tpos.trans tl)
  have tsub : 10*((L:ℝ)-T) > L := by
    rw [←Nat.cast_sub tl.le]
    exact_mod_cast tenth
  let q : ℝ := 1-(T:ℝ)/L
  have qpos : 1/10 < q := by
    dsimp only [q]
    have v : (T:ℝ)/L<9/10 := (div_lt_iff₀ lp).mpr (by linarith only [tsub])
    linarith only [v]
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kn
  have kp : (0:ℝ) < k := by linarith only [k1]
  have dp : 0 < D := by linarith only [large]
  have up := kp.trans ku
  have ep := up.trans ue
  have epos := ep.trans_le ordered
  change 1/e+1/E=q at mass
  have sec := one_div_le_one_div_of_le ep ordered
  have er : e < 20 := by
    have : 1/10 < 2/e := by rw [show (2:ℝ)/e=1/e+1/e by ring]; linarith only [sec,mass,qpos]
    have b := (lt_div_iff₀ ep).mp this
    linarith
  have kr : k<20 := by exact_mod_cast ku.trans (ue.trans er)
  have zr : z<21 := by
    have := (div_lt_one up).mpr ku
    exact_mod_cast (show (z:ℝ)<21 by linarith only [trace,this,ue,er])
  have c := chart k kr z zr ⟨kn,zn,field,five⟩
  let a : ℝ := (rootLower k z:ℝ)
  let b : ℝ := a+1/200
  let x := b/(1000*k)
  let y := q-x
  let H := score (L:ℝ) T q a b y
  have bounds : 0<y ∧ 0<H-x ∧ 3*x<(H-x)^2 := by
    change 0<q-x ∧ 0<H-x ∧ _
    dsimp [Box,score] at c
    dsimp [H,score,y,x,b,a,q]
    obtain ⟨first,second,third⟩ := c
    have cast {r s : ℚ} (h : r<s) : (r:ℝ)<(s:ℝ) := by exact_mod_cast h
    exact ⟨by simpa [Rat.cast_max] using cast first,
      by simpa [Rat.cast_max] using cast second,by simpa [Rat.cast_max] using cast third⟩
  obtain ⟨al,bu⟩ := root_bracket k z u kn ku trace
  change a ≤ u at al
  change u ≤ b at bu
  have ap : 0 ≤ a := by dsimp [a,rootLower]; positivity
  have xp : 0 ≤ x := div_nonneg (up.le.trans bu) (by positivity)
  have ex : 1/E ≤ x := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<1000*k)).mpr
    rw [one_div_mul_eq_div,div_le_iff₀ epos]
    calc
      1000*(k:ℝ) ≤ k*D := by nlinarith only [mul_le_mul_of_nonneg_left large kp.le]
      _ = u*E := ratio.symm
      _ ≤ b*E := mul_le_mul_of_nonneg_right bu epos.le
  have ye : y ≤ 1/e := by dsimp only [y]; linarith only [mass,ex]
  have first : (a*y)^2 ≤ (u/e)^2 := by
    apply (sq_le_sq₀ (mul_nonneg ap bounds.1.le) (div_pos up ep).le).mpr
    simpa only [mul_one_div] using mul_le_mul al ye bounds.1.le up.le
  have prod : (k:ℝ) ≤ u^2 := by nlinarith only [mul_nonneg up.le (show 0≤u-1 by linarith only [ku,k1]),ku]
  have inv : 1/D ≤ u/E := (div_le_div_iff₀ dp epos).mpr (by
    apply (mul_le_mul_iff_right₀ up).mp
    nlinarith only [mul_le_mul_of_nonneg_right prod dp.le,ratio])
  have pa : 1/D+u/e ≤ b*q := calc
    _ ≤ u/E+u/e := add_le_add inv le_rfl
    _ = u*q := by rw [←mass]; ring
    _ ≤ b*q := mul_le_mul_of_nonneg_right bu (by linarith only [qpos])
  have clamp : (max 0 (1-b*q))^2 ≤ (1-(1/D+u/e))^2 := by
    by_cases pos : 0 ≤ 1-b*q
    · rw [max_eq_right pos]
      exact (sq_le_sq₀ pos (by linarith only [pa,pos])).mpr (by linarith only [pa])
    · rw [max_eq_left (le_of_not_ge pos),zero_pow (by decide)]
      exact sq_nonneg _
  have ysq := (sq_le_sq₀ bounds.1.le (one_div_pos.mpr ep).le).mpr ye
  have lower : H ≤ U+V-1 := by
    dsimp only [H,score]
    linarith only [first,clamp,ysq,ordinary,signed]
  have upper := ((le_div_iff₀ epos).mpr (by simpa only [mul_comm] using moment)).trans
    (budget_bound epos xp ex)
  have neg := (Real.sqrt_lt' bounds.2.1).mpr bounds.2.2
  linarith only [upper,lower,neg]

end CatLib.RankFour
