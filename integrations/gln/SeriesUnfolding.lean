/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:44:42 +08:00
-/
import integrations.gln.SeriesColumns

/-! # Whittaker unfolding for arbitrary spherical lifts

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/WhittakerUnfolding/Main.
The Euler coefficients are taken directly from the partial series.
No rationality is required of the lifted Satake parameters.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}

/-- Both expressions use only the lower form, its Hecke data, and
the upper parameters. The second expression depends on the support. -/
def Equations (F : AdditiveCharacterFrame ka K Om) (x : P ka K) (w : Sat ka K Om)
    (s : ℤˣ) (g₀ : Fam ka K (k+1)) (d₀ : ℤ) (c₁ : Om)
    (A : Sat ka K Om) (η : Om) (φ : ResidueVectorForm Om x k) (d : ℤ) (u v : Om) : Prop :=
    let a : ℤ := (k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)
    F.sq ^ (d - d₀) * u = c₁ * ∑ᶠ n : ℕ, coeff (insert x F.T) (A.mul w) (d - d₀ - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (ResidueVectorHeckeSum F x) ((w x).map (· / F.sq ^ (k * x.deg))).toList n (FT F x 1 φ) g (Pi.single (Fin.last k) 1)) g₀ ∧
    ((∀ g ξ, ξ ≠ 0 → φ g ξ = 0) → F.sq ^ (d₀ + a - d) * v = c₁ * η ^ (k + 2) * ∑ᶠ n : ℕ, coeff (insert x F.T) (A.mul w).inv (d₀ + a - d - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map (fun y => (y * F.sq ^ (k * x.deg))⁻¹)).toList n φ g 0) g₀) ∧
    ((∀ g, φ g 0 = 0) → F.sq ^ (d₀ + a + (k + 2) * x.deg - d) * v = c₁ * η ^ (k + 2) * (w x).prod * ∑ᶠ n : ℕ, coeff (insert x F.T) (A.mul w).inv (d₀ + a + (k + 2) * x.deg - d - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map (fun y => (y * F.sq ^ (k * x.deg))⁻¹)).toList n (FT F x (-1) (ResidueVectorTransform F x φ)) (g * Pi.mulSingle x (Lo.pw (F.pi x) 1)) (Pi.single 0 ((s : ℤ) : Lo.κ x.1))) g₀)

def Expanded (F : AdditiveCharacterFrame ka K Om) (x : P ka K) (w : Sat ka K Om)
    (Wh : Fam ka K (k+2) → Om) (s : ℤˣ) (g₀ : Fam ka K (k+1))
    (κ κ' : Fam ka K (k+1) → Om) (d₀ : ℤ) (c₁ : Om) : Prop :=
  ∀ A η (φ : ResidueVectorForm Om x k) (d : ℤ),
    (∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ) → IsMulVecEquivariant φ →
    Equations F x w s g₀ d₀ c₁ A η φ d (DegreePairing F x 1 Wh κ φ d)
      (DegreePairing F x (cy (k+2) K) Wh κ' φ d)

/-- The two kernels and the mass factor at each place are chosen before
the upper parameters. The central translate is displayed separately. -/
def SeriesExpansion : Prop := ForAllCharacterFrames fun ka K Om _ _ _ _ F k =>
  ∀ s : ℤˣ, ∃ τ : Fam ka K (k+1), let t := tp F.pi (a0 F k)
    ∃ κ, Kap F t κ ∧ κ t = 1 ∧
      (∀ C : Om, C ≠ 0 → Kap F (t * τ) fun g => C * κ (g * τ⁻¹)) ∧
      ∀ x ∉ F.T, F.D x = 0 → ∃ a : Om, a ≠ 0 ∧
        ∀ w (Wh : Fam ka K (k+2) → Om), HasRankAndHeckeDeterminant F (k+2) w → Sph F w Wh →
        let C := oU Wh t
        Expanded F x w Wh s t κ (fun g => C * κ (g * τ⁻¹)) (hd (a0 F k) (k+1)) (a * C)

theorem series_unfolding_of : CuspFormHypothesesConjunction → LocalAlgebraFacts → WhittakerSumInvariance → LocalMatrixFunctionProperty → Mx → SeriesExpansion := by
  intro kf kl w3 cc mx ka K Om _ _ _ _ F k hF ne s
  obtain ⟨κ₀, hκ₀⟩ := exists_Kap (k := k) hF (kG1 kf)
  obtain ⟨τ, b, hb, ta, td, t1, t2, tw⟩ := exists_tau (k := k) hF s
  let t := tp F.pi (a0 F k)
  let κ := fun g => (κ₀ t)⁻¹ * κ₀ g
  have nz : κ₀ t ≠ 0 := hκ₀.2.2.1
  have hκ : Kap F t κ := kap_smul hκ₀ (inv_ne_zero nz)
  have trans := fun (C : Om) (hc : C ≠ 0) =>
    kap_tr hκ (τ := τ) (fun z hz => (t1 z fun e => hF.2.2.2.2.1 (e ▸ hz)).trans (centralDivisorElement_apply_eq_one (D_T hF (Finset.mem_insert_of_mem hz)))) t2 hc
  refine ⟨τ,κ,hκ,inv_mul_cancel₀ nz,trans,fun x hx hD => ?_⟩
  obtain ⟨c, cV, c0, v0, un, ev⟩ := core (k := k) kf hF hx mx w3
  have ev : FourierSideEigenvalueCondition hF κ cV := fun d f => ev d f hκ
  have q0 : (Nat.card ka : Om) ≠ 0 := hF.2.2.2.2.2.2.2.1 ▸ pow_ne_zero _ (sq_ne hF)
  have fr := frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD
  have ch : Lo.Chain := kl.2.2.2.2.2.1
  refine ⟨c * cV * ((Nat.card ka : Om) ^ de (a0 F k) * κ t),
    mul_ne_zero (mul_ne_zero c0 v0) (mul_ne_zero (zpow_ne_zero _ q0) hκ.2.2.1),
    fun w Wh hw h => ?_⟩
  have hC := oU_tp_a0_ne_zero kf mx hF hw h
  have hκ' := trans _ hC
  dsimp only
  intro A η φ d hd hE
  unfold Equations
  intro a
  dsimp only [t] at *
  by_cases h0 : φ = 0
  · subst h0
    have z1 : ∀ s, FT F x s (0 : ResidueVectorForm Om x k) = 0 := fun s => by funext g y; simp [Cv.FT]
    have z2 : ResidueVectorTransform F x (0 : ResidueVectorForm Om x k) = 0 := by
      funext g y
      by_cases hy : y = 0
      · exact hy ▸ (residueVectorTransform_vecMul_residueMatrix_inv ch fr hE (fun _ => rfl) g).1
      · obtain ⟨u, hu, rfl⟩ := trans_row hy (Fin.last k)
        exact (residueVectorTransform_vecMul_residueMatrix_inv ch fr hE (fun _ => rfl) g).2 u hu
    have z3 := Pw_apply_zero (Om := Om) (R := Cv.ResidueVectorHeckeSum (k := k) F x) fun i => by funext g y; simp [Cv.ResidueVectorHeckeSum, lc]
    have z4 := Pw_apply_zero (Om := Om) (R := ResidueFormHeckeOperator (k := k) F x) fun i => by funext g y; simp [ResidueFormHeckeOperator, lc]
    have z5 : wh F (fun _ : Fam ka K (k + 1) => 0) = 0 := whittaker_eq_of_isWhittakerFunction kf hF isWhittakerFunction_zero_zero
    simp only [z1, z2, z3, z4, z5, DegreePairing, DegreeClassIntegral, Pi.zero_apply, mul_zero, finsum_zero, zero_div, implies_true, and_self]
  obtain ⟨W, rw, hQ, tj, hE', wb, wn, wz⟩ := exists_W kf kl hF hx hd hE h0
  have hA := dat_A kf hF hd h0
  have hη : η ^ (k + 2) ≠ 0 := pow_ne_zero _ fun e => h0 (funext fun g => funext fun ξ => by
    simpa [e] using (hd ξ).2.2.2 b (g * b⁻¹) hb)
  have tw := tw x W η wb wn
  have rp := fun i (φ W : ResidueVectorForm Om x k) h => (rw_R kf kl hF i φ W h).1
  have rm := fun i (φ W : ResidueVectorForm Om x k) h => (rw_R kf kl hF i φ W h).2
  obtain ⟨-, u1, u2⟩ := un d hw ne h (Or.inl rfl) hκ hd hE rw hQ tj
  obtain ⟨v1, v2, v3⟩ := un d hw ne h (Or.inr rfl) hκ' hd hE rw hQ tj
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · simp only [whittaker_eq_of_isWhittakerFunction kf hF (isResidueVectorWhittakerFunction_power_sum kf hF rp (residueWhittakerPair_fourierTransform kf hF rw 1) _ _ _)]
    rw [u2, mul_left_comm, series_cl1 kf kl mx hF hw h hx cc hD hκ hA hQ hE' d ev u1]; ring
  · simp only [whittaker_eq_of_isWhittakerFunction kf hF (isResidueVectorWhittakerFunction_power_sum kf hF rm rw _ _ _)]
    rw [v3, mul_left_comm, show B2.hd (a0 F k) (k + 1) + a - d = B2.hd (a0 F k) (k + 1) - (d - a) by ring,
      series_cl2 kf kl mx hF hw h hx t1 cc hD hκ hA hQ hE' d ev ta td t2 hC hη tw hκ' (fun ξ e => wz ξ fun g => z g ξ e) v2, Pi.single_zero]; ring
  · simp only [whittaker_eq_of_isWhittakerFunction kf hF (isWhittakerFunction_translate (kWU kf) (fr_neg hF) (isResidueVectorWhittakerFunction_power_sum kf hF rm (residueWhittakerPair_fourierTransform kf hF (residueWhittakerPair_residueVectorTransform kf hF ch fr hE z hE' (wz 0 z) rw) (-1)) _ _ _) (ad_single _ _))]
    rw [v3, mul_left_comm, show B2.hd (a0 F k) (k + 1) + a + (k + 2) * x.deg - d = B2.hd (a0 F k) (k + 1) - (d - (a + (k + 2) * x.deg)) by ring,
      series_cl3 kf kl mx hF hw h hx t1 cc hD hκ hA hQ hE' d ev ta td t2 hC hη tw hκ' tj (wz 0 z) v1]; ring

open PadicSections.G.PurityGeneralLinear in
theorem series_unfolding : SeriesExpansion :=
  series_unfolding_of purityMain_kf localAlgebraFacts_holds
    (whittakerSumInvariance_of purityMain_kf localAlgebraFacts_holds) cC_holds matrix_identities_hold

open Lean in
run_cmd do
  for name in [``series_unfolding] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
