/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:23:10 +08:00
-/
import integrations.gln.ReverseFactors
import integrations.gln.DualMatrix

/-! # Recognizing both Euler polynomials in the characteristic zero fibers -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory GaussianElimination KroneckerEigenvalues
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {l p r d m : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {H : Subgroup (GK K)} {Z : ValuationSubringSet K} {R : Type} [CommRing R]
    {O Λ : Type} [CommRing O] [Ring Λ] [Algebra O Λ]

theorem polynomial_unique {κ : GK K → R[X]} {P Q : R[X]}
    (a : IsLFunctionQuotient p H Z κ P 1) (b : IsLFunctionQuotient p H Z κ Q 1) : P = Q := by
  ext i
  have w := dvd_sub (dvd_mul_of_dvd_right (b.2 (i+1)) P) (dvd_mul_of_dvd_right (a.2 (i+1)) Q)
  rw [mul_sub,mul_sub,mul_one,mul_one,mul_left_comm P Q,sub_sub_sub_cancel_left] at w
  exact (sub_eq_zero.mp (by rw [← coeff_sub];exact X_pow_dvd_iff.mp w i (by omega))).symm

local notation "E" => PadicAlgClosure₃ l

theorem roots_of_matrix [Algebra O E] (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    {π : H → Λ} {A : Matrix (Fin m) (Fin m) Λ} (a : EulerMatrix l p O Z π r A)
    (τ : Λ →ₐ[O] Matrix (Fin d) (Fin d) E) (f : MatrixValuedFunction (GK K) E d)
    (hf : IsEllAdicRepUnramifiedOff H Z f)
    (hn : ∀ v, (∀ g ∈ barPart p H, v ᵥ* f g = v) → v = 0)
    (hk : ∀ g : H, k1 f g.1⁻¹ = (τ (π g)).charpolyRev) :
    ∃ Y, TraceSumsEqPowerSumDifference p H Z f Y 0 ∧
      pp Y = expand E r (bm τ.toRingHom ((p^r : ℕ) • A)).charpolyRev := by
  obtain ⟨Y,Y',q,t⟩ := join5d.2.2.2.1 l p ka K h H Z d f hH hZ hV hf
  have e := (t hn).1
  subst Y'
  have z := p2 l p ka K h H Z d f hH hf Y 0 q
  rw [show pp (0 : Multiset E) = 1 by simp [pp]] at z
  exact ⟨Y,q,polynomial_unique z (a d τ _ hk)⟩

theorem matrix_reversal [Algebra O R] [IsLocalRing R] (τ : Λ →ₐ[O] Matrix (Fin d) (Fin d) R)
    {A B : Matrix (Fin m) (Fin m) Λ} (ab : GroupInverse A B)
    (hp : IsUnit (p : R)) (hr : 1 ≤ r) :
    let P := expand R r (bm τ.toRingHom ((p^r : ℕ) • A)).charpolyRev
    IsUnit P.leadingCoeff ∧ dilate (p : R) P.reverse =
      C P.leadingCoeff * expand R r (bm τ.toRingHom B).charpolyRev := by
  have e : bm τ.toRingHom ((p^r : ℕ) • A) = ((p : R)^r) • bm τ.toRingHom A := by
    ext i j
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    simp only [bm,of_apply,Matrix.smul_apply,map_nsmul]
  rw [e]
  exact (ab.blocks τ.toRingHom).reversal hp hr

theorem inverse_roots [Algebra O E] (τ : Λ →ₐ[O] Matrix (Fin d) (Fin d) E)
    {A B : Matrix (Fin m) (Fin m) Λ} (ab : GroupInverse A B)
    (hp : p.Prime) (hr : 1 ≤ r) {f : MatrixValuedFunction (GK K) E d}
    {Y : Multiset E} (q : TraceSumsEqPowerSumDifference p H Z f Y 0)
    (e : pp Y = expand E r (bm τ.toRingHom ((p^r : ℕ) • A)).charpolyRev) :
    pp (Y.map ((p : E) / ·)) = expand E r (bm τ.toRingHom B).charpolyRev := by
  have h := matrix_reversal τ ab (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hr
  dsimp only at h
  rw [← e,reversal_roots _ Y (fun y hy => by
    have n := q.1 y (by simp [hy])
    rintro rfl
    simp at n)] at h
  exact (h.1.map C).mul_right_inj.mp h.2

open TwistedGroupRingMap
local notation "D" => PadicAlgClosureIntegers₅ l

theorem both_roots [Algebra D Λ] (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    {π : H →* Λ} (πo : IsOpen (π.ker : Set H)) (πI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → π g = 1)
    (z : H) (hz : z.1 ∈ barPart p H) (hu : IsUnit (1 - π z))
    {n : ℕ} {A : Matrix (Fin m) (Fin m) Λ} {U V : Matrix (Fin n) (Fin n) Λ}
    (hr : 1 ≤ r) (a : EulerMatrix l p D Z π r A)
    (u : EulerMatrix l p D Z (fun g : H => π g⁻¹) r U) (uv : GroupInverse U V)
    (τ : Λ →ₐ[D] Matrix (Fin d) (Fin d) E) :
    ∃ (f : MatrixValuedFunction (GK K) E d) (Y Yv : Multiset E),
      IsEllAdicRepUnramifiedOff H Z f ∧ (∀ g : H, du f g = τ (π g)) ∧
      TraceSumsEqPowerSumDifference p H Z f Y 0 ∧
      TraceSumsEqPowerSumDifference p H Z (du f) Yv 0 ∧
      pp Y = expand E r (bm τ.toRingHom ((p^r : ℕ) • A)).charpolyRev ∧
      pp (Yv.map ((p : E) / ·)) = expand E r (bm τ.toRingHom V).charpolyRev := by
  have lcπ : IsLocallyConstant π :=
    (FoxDerivatives.lc π.toHomUnits (by
      convert πo using 1
      ext g; exact Units.ext_iff)).comp Units.val
  let σ : H →* Matrix (Fin d) (Fin d) E := τ.toMonoidHom.comp π
  obtain ⟨f,f1,f2⟩ := rc H hH Z σ (lcπ.comp τ) fun g hg => by
    have t : σ g = 1 := (congrArg τ (πI g hg)).trans (map_one τ)
    rw [← mul_one (σ g⁻¹),← t,← map_mul,inv_mul_cancel,map_one,t]
  have f3 : ∀ g : H, du f g = σ g := fun g => by
    rw [du,← Subgroup.coe_inv,f2,inv_inv,transpose_transpose]
  have un : IsUnit (1 - σ z) := by change IsUnit (1 - τ (π z)); simpa only [map_sub,map_one] using hu.map τ
  have inv : z.1⁻¹ ∈ barPart p H :=
    ⟨H.inv_mem hz.1,fun x hx => by
      change z.1.symm x = x
      rw [AlgEquiv.symm_apply_eq,hz.2 _ hx]⟩
  obtain ⟨Y,t,e⟩ := roots_of_matrix h hH hZ hV a τ f f1 (fun v hv => by
    have k := hv _ inv
    rw [← Subgroup.coe_inv,f2,inv_inv,vecMul_transpose] at k
    apply mulVec_injective_of_isUnit un
    rw [sub_mulVec,one_mulVec,k,sub_self,mulVec_zero]) (fun g => by
      rw [k1,← Subgroup.coe_inv,f2,inv_inv,transpose_factor];rfl)
  obtain ⟨Yv,tv,ev⟩ := roots_of_matrix h hH hZ hV u τ (du f)
    (DualityPart03.isEllAdicRepUnramifiedOff_dual f1) (fun v hv => by
      have k := hv _ hz
      rw [f3] at k
      apply vecMul_injective_of_isUnit un
      dsimp only
      rw [vecMul_sub,vecMul_one,k,sub_self,zero_vecMul]) (fun g => by
        rw [k1,← Subgroup.coe_inv,f3];rfl)
  exact ⟨f,Y,Yv,f1,f3,t,tv,e,inverse_roots τ uv h.1 hr tv ev⟩

open Lean in
run_cmd do
  for name in [``polynomial_unique,``roots_of_matrix,``matrix_reversal,``inverse_roots,
      ``both_roots] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
