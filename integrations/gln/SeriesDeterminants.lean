/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:13:54 +08:00
-/
import integrations.gln.LocalPolynomials

/-! # Specializing products of integral determinants

The block elimination is adapted from constantterm/gln at
9924a353b78b2920c20fdf585ae0e302d6206451 (Apache 2.0, see LICENSES/gln),
LFunctions/GroupRingDeterminant/GaussianElimination.lean. We allow
noncommutative constant coefficients and invert the pivot as a series.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix PowerSeries PadicSections PadicSections.G FunctionFieldLanglands
open HE ProductFormulaTraceTheory GaussianElimination TruncatedEulerProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {Λ : Type} [Ring Λ]

private theorem pivot (a : Matrix Unit Unit Λ⟦X⟧) (h : a.map constantCoeff = 1) :
    ∃ b : (Matrix Unit Unit Λ⟦X⟧)ˣ, a = b.val := by
  have ha : constantCoeff (a () ()) = (1 : Λˣ).val := by
    simpa using congrArg (fun M : Matrix Unit Unit Λ => M () ()) h
  refine ⟨⟨a, Matrix.of fun _ _ => invOfUnit (a () ()) 1, ?_, ?_⟩, rfl⟩
  · ext1 i j
    simpa [Matrix.mul_apply] using mul_invOfUnit (a () ()) 1 ha
  · ext1 i j
    simpa [Matrix.mul_apply] using invOfUnit_mul (a () ()) 1 ha

private theorem eliminate (m : ℕ) : ∀ A : Matrix (Fin m) (Fin m) Λ⟦X⟧, A.map constantCoeff = 1 →
    ∃ u : Λ⟦X⟧, constantCoeff u = 1 ∧
    ∀ (R d : Type) [CommRing R] [Fintype d] [DecidableEq d] (ρ : Λ⟦X⟧ →+* Matrix d d R),
      (bm ρ A).det = (ρ u).det := by
  let ε : Λ⟦X⟧ →+* Λ := constantCoeff
  induction m with
  | zero => exact fun A _ => ⟨1, map_one _, fun R d _ _ _ ρ => by simp⟩
  | succ m ih =>
    intro A hA
    let e : Unit ⊕ Fin m ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp [add_comm])
    have h : (A.submatrix e e).map ε = 1 := by rw [← submatrix_map, hA, submatrix_one_equiv]
    simp only [← fun (R d : Type) [CommRing R] [Fintype d] [DecidableEq d] (ρ : Λ⟦X⟧ →+* Matrix d d R) => det_bm_submatrix_equiv ρ e A]
    rw [← fromBlocks_toBlocks (A.submatrix e e)] at h ⊢
    generalize (A.submatrix e e).toBlocks₁₁ = a at h ⊢
    generalize (A.submatrix e e).toBlocks₁₂ = b at h ⊢
    generalize (A.submatrix e e).toBlocks₂₁ = c at h ⊢
    generalize (A.submatrix e e).toBlocks₂₂ = d at h ⊢
    rw [fromBlocks_map, ← fromBlocks_one, fromBlocks_inj] at h
    obtain ⟨h1, h2, -, h4⟩ := h
    obtain ⟨a, rfl⟩ := pivot a h1
    obtain ⟨u, hu, H⟩ := ih (d - c * a⁻¹.val * b) (by rw [Matrix.map_sub _ (map_sub ε), Matrix.map_mul, h2, h4]; simp)
    refine ⟨a.val () () * u, by rw [map_mul, hu, mul_one]; exact congrFun (congrFun h1 ()) (), fun R k _ _ _ ρ => ?_⟩
    let _ : Invertible (bm ρ a.val) := ⟨bm ρ a⁻¹.val, by rw [← blockMatrix_mul₉, a.inv_mul, blockMatrix_one₈], by rw [← blockMatrix_mul₉, a.mul_inv, blockMatrix_one₈]⟩
    rw [det_bm_fromBlocks, det_fromBlocks₁₁, map_mul, det_mul, det_bm_unit, ← H, bm_map_sub, blockMatrix_mul₉, blockMatrix_mul₉]; rfl

theorem series_determinant {m r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin m) (Fin m) Λ) :
    ∃ u : Λ⟦X⟧, constantCoeff u = 1 ∧
      ∀ (R : Type) [CommRing R] (d : ℕ) (ρ : Λ →+* Matrix (Fin d) (Fin d) R),
        hd ρ u = (Polynomial.expand R r (bm ρ A).charpolyRev : Polynomial R) := by
  have z (y : Λ) : constantCoeff (monomial r y) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right (by omega)]
  obtain ⟨u,a,b⟩ := eliminate m (1 - A.map (monomial r)) (by
    ext i j
    by_cases h : i = j <;> simp [h,z,one_apply])
  refine ⟨u,a,fun R _ d ρ => ?_⟩
  have e : bm (ps ρ) (A.map (monomial r)) = (bm ρ A).map (monomial r) := by
    ext1 i j; simp [bm, ps_mon]
  change (ps ρ u).det = _
  rw [← b, bm_map_sub, blockMatrix_one₈, e, ex_det]

theorem series_product {K : Type} [Field K] {H : Subgroup (GK K)} {p : ℕ}
    (S : Finset (PlaceOrbitQuotient H)) (hS : ∀ o ∈ S, 1 ≤ dg p H o.out)
    (B : PlaceOrbitQuotient H → Λ) :
    ∃ u : Λ⟦X⟧, constantCoeff u = 1 ∧
      ∀ (R : Type) [CommRing R] (d : ℕ) (ρ : Λ →+* Matrix (Fin d) (Fin d) R),
        hd ρ u = (localProduct p S ρ B : Polynomial R) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp [localProduct]⟩
  | insert o S ho ih =>
    obtain ⟨u,a,b⟩ := ih (fun i hi => hS _ (Finset.mem_insert_of_mem hi))
    have h := hS o (Finset.mem_insert_self _ _)
    have z : constantCoeff (monomial (dg p H o.out) (B o)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right (by omega)]
    refine ⟨(1 - monomial (dg p H o.out) (B o)) * u,by simp [a,z],fun R _ d ρ => ?_⟩
    rw [map_mul,hd_one_sub_monomial,b]
    simp [localProduct,Finset.prod_insert ho]

variable {O G k : Type} [CommRing O] [Group G] [Finite G] [Field k] [CharZero k]
    [IsAlgClosed k] [Algebra O k] {R : Type} [CommRing R] [Algebra O R] {d : ℕ}

local notation "L" => MonoidAlgebra O G

theorem transfer_series (hi : Function.Injective (algebraMap O k))
    {u v : L⟦X⟧} (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (eq : ∀ n (τ : L →ₐ[O] Matrix (Fin n) (Fin n) k), hd τ.toRingHom u = hd τ.toRingHom v)
    (ρ : L →ₐ[O] Matrix (Fin d) (Fin d) R) : hd ρ.toRingHom u = hd ρ.toRingHom v := by
  let w := u * invOfUnit v 1
  have he := mul_invOfUnit v 1 hv
  have hw : constantCoeff w = 1 := by simp [w,hu]
  let A : Matrix Unit Unit L⟦X⟧ := Matrix.of fun _ _ => w
  let e : Fin 1 ≃ Unit := Fintype.equivOfCardEq (by simp)
  let W := A.submatrix e e
  have hW : W.map (coeff 0) = 1 := by
    ext1 i j
    simp [W,A,hw,one_apply,Subsingleton.elim i j]
  have t : hd ρ.toRingHom w = 1 := by
    change (ps ρ.toRingHom (A () ())).det = 1
    rw [← det_bm_unit,← det_bm_submatrix_equiv _ e]
    refine LeadingCoefficient.det_powerSeries_block_matrix_eq_one
      DworkTheory.groupRingSeriesDetEqOne_holds k hi 1 (fun n => W.map (coeff n)) hW ?_ R d ρ
    intro n τ
    change (bm (ps τ.toRingHom) W).det = 1
    rw [show W = A.submatrix e e from rfl,det_bm_submatrix_equiv,det_bm_unit]
    change hd τ.toRingHom (u * _) = 1
    rw [map_mul,eq,← map_mul,he,map_one]
  unfold w at t
  rw [map_mul] at t
  have z := congrArg (hd ρ.toRingHom) he
  rw [map_mul,map_one] at z
  linear_combination hd ρ.toRingHom v * t - hd ρ.toRingHom u * z

theorem transfer_duality (hi : Function.Injective (algebraMap O k))
    {K : Type} [Field K] {H : Subgroup (GK K)} {p r m m' : ℕ}
    (hr : 1 ≤ r) (A : Matrix (Fin m) (Fin m) L) (A' : Matrix (Fin m') (Fin m') L)
    (S : Finset (PlaceOrbitQuotient H)) (hS : ∀ o ∈ S, 1 ≤ dg p H o.out)
    (B C : PlaceOrbitQuotient H → L)
    (eq : ∀ n (τ : L →ₐ[O] Matrix (Fin n) (Fin n) k),
      Polynomial.expand k r (bm τ.toRingHom A).charpolyRev * localProduct p S τ.toRingHom C =
      Polynomial.expand k r (bm τ.toRingHom A').charpolyRev * localProduct p S τ.toRingHom B)
    (ρ : L →ₐ[O] Matrix (Fin d) (Fin d) R) :
      Polynomial.expand R r (bm ρ.toRingHom A).charpolyRev * localProduct p S ρ.toRingHom C =
      Polynomial.expand R r (bm ρ.toRingHom A').charpolyRev * localProduct p S ρ.toRingHom B := by
  obtain ⟨a,a0,ha⟩ := series_determinant hr A
  obtain ⟨b,b0,hb⟩ := series_determinant hr A'
  obtain ⟨x,x0,hx⟩ := series_product S hS B
  obtain ⟨y,y0,hy⟩ := series_product S hS C
  apply Polynomial.coe_injective R
  rw [Polynomial.coe_mul,Polynomial.coe_mul,← ha,← hb,← hx,← hy,← map_mul,← map_mul]
  apply transfer_series hi (by simp [a0,y0]) (by simp [b0,x0]) _ ρ
  intro n τ
  rw [map_mul,map_mul,ha,hb,hx,hy,← Polynomial.coe_mul,← Polynomial.coe_mul,eq]

open Lean in
run_cmd do
  for name in [``series_determinant,``series_product,``transfer_series,``transfer_duality] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
