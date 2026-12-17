/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:11:29 +08:00
-/
module

public import CatLib.Classification.RankFour.FreeInvolutionSpectrum

/-! # Quotient norms for the two free-involution character pairs -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FreeInvolution
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter CharacterProjector Exceptional
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Away from t=0 the two roots of X²−tX−1 are Galois conjugate:
an integral rational root would have to be a unit in ℤ. -/
theorem root_conjugate {t : ℤ} {r : ℝ} (nz : t≠0)
    (sq : r^2=1+(t:ℝ)*r) (int : IsIntegral ℤ (r:ℂ)) :
    ∃ σ : G, σ (r:ℂ)=(t:ℂ)-(r:ℂ) := by
  by_cases fix : ∀ σ : G, σ (r:ℂ)=(r:ℂ)
  · obtain ⟨a,ha⟩ := integer_of_fixed_complex int fix
    have ar : (a:ℝ)=r := by exact_mod_cast ha
    rw [←ar] at sq
    have eq : a*(a-t)=1 := by exact_mod_cast (by nlinarith only [sq] : (a:ℝ)*(a-(t:ℝ))=1)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one eq with h|h <;> rw [h] at eq <;> omega
  push Not at fix
  obtain ⟨σ,move⟩ := fix
  have eq : (r:ℂ)^2=1+(t:ℂ)*(r:ℂ) := by exact_mod_cast sq
  have s : σ (r:ℂ)^2=1+(t:ℂ)*σ (r:ℂ) := by simpa using congrArg σ eq
  refine ⟨σ,sub_eq_zero.mp ?_⟩
  apply (mul_eq_zero.mp (show (σ (r:ℂ)-(r:ℂ))*(σ (r:ℂ)-((t:ℂ)-(r:ℂ)))=0 by
    linear_combination s-eq)).resolve_left (sub_ne_zero.mpr move)

theorem positive_embedding {t : ℤ} {r : ℝ} (nz : t≠0)
    (sq : r^2=1+(t:ℝ)*r) (int : IsIntegral ℤ (r:ℂ)) :
    ∃ σ : G,σ (r:ℂ)=(root (t:ℝ):ℂ) := by
  have roots : (r-root (t:ℝ))*(r-((t:ℝ)-root t))=0 := by linear_combination sq-root_square (t:ℝ)
  rcases mul_eq_zero.mp roots with h|h
  · exact ⟨AlgEquiv.refl,congrArg ((↑):ℝ→ℂ) (sub_eq_zero.mp h)⟩
  obtain ⟨σ,v⟩ := root_conjugate nz sq int
  refine ⟨σ,v.trans ?_⟩
  have z : (t:ℝ)-r=root t := by linarith only [h]
  exact_mod_cast z

/-- Integrality of the two codegree quotients implies divisibility of
the two discriminants. This includes the double rational codegree at
parameter zero. -/
theorem discriminant_divides {s t : ℤ} {r : ℝ} (sq : r^2=1+(s:ℝ)*r)
    (int : IsIntegral ℤ (r:ℂ))
    (q₁ : IsIntegral ℤ ((mass r/mass (root t):ℝ):ℂ))
    (q₂ : IsIntegral ℤ ((mass r/mass ((t:ℝ)-root t):ℝ):ℂ)) :
    t^2+4 ∣ s^2+4 := by
  let den := 4*((t:ℝ)^2+4)
  have nz : den≠0 := by dsimp [den]; positivity
  have q : IsIntegral ℤ (((mass r)^2/den:ℝ):ℂ) := by
    have eq : (mass r/mass (root t))*(mass r/mass ((t:ℝ)-root t))=(mass r)^2/den := by
      rw [div_mul_div_comm,(masses (root_square (t:ℝ))).1]; simp [den,pow_two]
    simpa only [←Complex.ofReal_mul,eq] using q₁.mul q₂
  have q' : IsIntegral ℤ (((mass ((s:ℝ)-r))^2/den:ℝ):ℂ) := by
    by_cases z : s=0
    · subst s; simpa [mass] using q
    obtain ⟨σ,eq⟩ := root_conjugate z sq int
    have ev : σ (((mass r)^2/den:ℝ):ℂ)=(((mass ((s:ℝ)-r))^2/den:ℝ):ℂ) := by
      simp [mass,den,eq,map_ofNat]
    exact ev ▸ q.map (σ.toAlgHom.restrictScalars ℤ)
  let k : ℚ := ((s:ℚ)^2+4)/((t:ℚ)^2+4)
  have nt : (t:ℝ)^2+4≠0 := by positivity
  have prod : ((mass r)^2/den)*((mass ((s:ℝ)-r))^2/den)=(k:ℝ)^2 := by
    rw [div_mul_div_comm,←mul_pow,(masses sq).1]
    dsimp [k,den]; push_cast; field_simp [nt]
  have ki : IsIntegral ℤ (k:ℂ) := IsIntegral.of_pow (by decide : 0<2) (by
    simpa only [←Complex.ofReal_mul,prod,Complex.ofReal_pow,Complex.ofReal_ratCast] using q.mul q')
  have kr : IsIntegral ℤ k := (isIntegral_algebraMap_iff (B:=ℂ)).mp ki
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp kr
  change (z:ℚ)=((s:ℚ)^2+4)/((t:ℚ)^2+4) at hz
  replace hz := (eq_div_iff (by positivity : (t:ℚ)^2+4≠0)).mp hz
  exact ⟨z,by exact_mod_cast ((mul_comm _ _).trans hz).symm⟩

end CatLib.RankFour.FreeInvolution
