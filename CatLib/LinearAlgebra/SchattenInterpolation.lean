/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:56:04 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenCurve

/-! # Linear and bilinear interpolation in finite tracial algebras

Riesz–Thorin for Schatten norms with a faithful positive trace, as used
in Proposition 4.3 of Liu–Palcoux–Wu. The trace can be unnormalized.
The output exponent is interpolated by duality, also for operator norm
or trace norm at either end.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open WeightedLp
open scoped Classical ComplexOrder
variable {A B C : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [FiniteDimensional ℂ A]
    [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] [FiniteDimensional ℂ B]
    [Ring C] [Algebra ℂ C] [StarRing C] [StarModule ℂ C] [FiniteDimensional ℂ C]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} {v : C →ₗ[ℂ] ℂ}
    (ht : IsPositiveTrace t) (hu : IsPositiveTrace u) (hv : IsPositiveTrace v)
    {θ a b c d r s K L : ℝ}

theorem curve_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) {f : ℂ → A} (hf : StripCurve f)
    (l : ∀ z : ℂ, z.re = 0 → ht.schatten a (f z) ≤ K)
    (r : ∀ z : ℂ, z.re = 1 → ht.schatten b (f z) ≤ L) :
    ht.schatten (interp θ a b) (f θ) ≤ K ^ (1-θ) * L ^ θ := by
  rcases hθ.1.eq_or_lt with e|p
  · subst θ
    simpa [interp] using l 0 Complex.zero_re
  rcases hθ.2.eq_or_lt with e|q
  · subst θ
    simpa [interp] using r 1 Complex.one_re
  apply ht.schatten_le_mul (interp_mem hθ ha hb)
    (mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg hL _))
  intro y hy
  obtain ⟨g,hg,e,l',r'⟩ := ht.curve (θ := θ) ⟨p,q⟩ (compl_mem ha) (compl_mem hb) y
  rw [interp_compl] at l' r'
  have h := ((hf.mul hg).map t).scalar
  rw [← e]
  refine h.three_lines (z := θ) ?_ ?_ hθ
  · intro z hz
    exact (ht.holder_mul ha _ _).trans ((mul_le_mul_of_nonneg_right (l z hz)
      (ht.schatten_nonneg _ _)).trans (mul_le_of_le_one_right hK ((l' z hz).trans hy)))
  intro z hz
  exact (ht.holder_mul hb _ _).trans ((mul_le_mul_of_nonneg_right (r z hz)
    (ht.schatten_nonneg _ _)).trans (mul_le_of_le_one_right hL ((r' z hz).trans hy)))

omit ht hu hv in
theorem interp_scale (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    (K*x) ^ (1-θ) * (L*x) ^ θ = (K ^ (1-θ) * L ^ θ) * x := by
  rw [Real.mul_rpow hK hx,Real.mul_rpow hL hx,mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,Real.rpow_one]

-- Keep unification from unfolding the chosen spectral resolutions.
attribute [local irreducible] schatten

theorem interpolate (T : A →ₗ[ℂ] B) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (l : ∀ x, hu.schatten r (T x) ≤ K * ht.schatten a x)
    (m : ∀ x, hu.schatten s (T x) ≤ L * ht.schatten b x)
    (x : A) : hu.schatten (interp θ r s) (T x) ≤
      K ^ (1-θ) * L ^ θ * ht.schatten (interp θ a b) x := by
  rcases hθ.1.eq_or_lt with e|p
  · subst θ
    simpa [interp] using l x
  rcases hθ.2.eq_or_lt with e|q
  · subst θ
    simpa [interp] using m x
  obtain ⟨f,hf,e,u,v⟩ := ht.curve (θ := θ) ⟨p,q⟩ ha hb x
  have z := ht.schatten_nonneg (interp θ a b) x
  rw [← interp_scale hθ hK hL z]
  exact (congrArg (fun y => hu.schatten (interp θ r s) (T y)) e).symm.trans_le
    (hu.curve_le hθ hr hs (mul_nonneg hK z) (mul_nonneg hL z) (hf.map T)
      (fun w hw => (l (f w)).trans (mul_le_mul_of_nonneg_left (u w hw) hK))
      (fun w hw => (m (f w)).trans (mul_le_mul_of_nonneg_left (v w hw) hL)))

def BilinearBound (T : A →ₗ[ℂ] B →ₗ[ℂ] C) (a b r K : ℝ) : Prop :=
  ∀ x y, hv.schatten r (T x y) ≤ K * (ht.schatten a x * hu.schatten b y)

theorem interpolate_bilinear (T : A →ₗ[ℂ] B →ₗ[ℂ] C) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (l : ht.BilinearBound hu hv T a c r K) (m : ht.BilinearBound hu hv T b d s L) :
    ht.BilinearBound hu hv T (interp θ a b) (interp θ c d) (interp θ r s) (K ^ (1-θ) * L ^ θ) := by
  rcases hθ.1.eq_or_lt with e|p
  · subst θ
    simpa [interp] using l
  rcases hθ.2.eq_or_lt with e|q
  · subst θ
    simpa [interp] using m
  intro x y
  obtain ⟨f,hf,ef,lf,rf⟩ := ht.curve (θ := θ) ⟨p,q⟩ ha hb x
  obtain ⟨g,hg,eg,lg,rg⟩ := hu.curve (θ := θ) ⟨p,q⟩ hc hd y
  have z := mul_nonneg (ht.schatten_nonneg (interp θ a b) x)
    (hu.schatten_nonneg (interp θ c d) y)
  rw [← interp_scale hθ hK hL z]
  have e : T (f θ) (g θ) = T x y := by rw [ef,eg]
  rw [← e]
  refine hv.curve_le hθ hr hs (mul_nonneg hK z) (mul_nonneg hL z) (hf.bilin hg T) ?_ ?_
  · intro w hw
    exact (l (f w) (g w)).trans (mul_le_mul_of_nonneg_left (mul_le_mul (lf w hw) (lg w hw)
      (hu.schatten_nonneg _ _) (ht.schatten_nonneg _ _)) hK)
  intro w hw
  exact (m (f w) (g w)).trans (mul_le_mul_of_nonneg_left (mul_le_mul (rf w hw) (rg w hw)
    (hu.schatten_nonneg _ _) (ht.schatten_nonneg _ _)) hL)

end CatLib.IsPositiveTrace
