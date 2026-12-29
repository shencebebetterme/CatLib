/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:54:55 +08:00
-/
module

public import CatLib.NumberTheory.UnipotentMoment
public import CatLib.NumberTheory.RadicalConductor
public import CatLib.Modular.CongruenceCoordinates

/-! # Twist moments of two rows whose difference is a single radical -/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate IntermediateField Classical
open QuadraticCharacter
variable {N : ℕ} [NeZero N] {L : Type*} [Fintype L]
local notation "V" => EuclideanSpace ℂ L
local notation "R" => ZMod N
variable {θ : L → ℂ} {S : L → L → ℂ} (M : CongruenceMatrices (N := N) θ S)

theorem norm_difference {i j : L} (ne : i ≠ j) :
    ‖basisVector i - basisVector j‖^2 = 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ,inner_sub_left,inner_sub_right,inner_sub_right]
  norm_num [basisVector,EuclideanSpace.inner_single_left,ne,Ne.symm ne]

theorem moment_coord (y : V) (x : ℂ) (b : L → ℤ)
    (row : ∀ i, y i * x = b i) (k : ℕ) :
    inner ℂ (M.action (upper (k:R)) y) y * ((‖x‖^2 : ℝ) : ℂ) =
      ∑ i, (θ i)⁻¹ ^ k * (b i : ℂ)^2 := by
  rw [PiLp.inner_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have one := Complex.norm_eq_one_of_pow_eq_one (M.upper_pow_level i) (NeZero.ne N)
  rw [upper_coord_pow M,RCLike.inner_apply,map_mul,map_pow,
    ← Complex.inv_eq_conj one,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have e := congrArg (starRingEnd ℂ) (row i)
  rw [map_mul,map_intCast] at e
  calc
    _ = (θ i)⁻¹ ^ k * ((y i*x)*(conj (y i)*conj x)) := by ring
    _ = _ := by rw [row,e,sq]

private theorem projected_mass (χ : DirichletCharacter ℂ N) (v : V) (x : ℂ) (b : L → ℤ)
    (fixed : ∀ a : R, M.action (upper a) v = v)
    (eigen : ∀ u : Rˣ, M.action (diagonal u) v = χ u • v)
    (row : ∀ i, M.action (inversion R) v i * x = b i)
    {a k : ℕ} (dvd : a ∣ χ.conductor) (co : Nat.Coprime a k)
    (t : Finset L) (ht : ∀ i ∈ t, θ i ^ k = 1) :
    (∑ i ∈ t, (b i : ℝ)^2) * a ≤ ‖v‖^2 * ‖x‖^2 := by
  let y := M.action (inversion R) v
  let w := unipotentProjection M.action k y
  have coord (i : L) (hi : i ∈ t) : w i = y i := by
    have f : M.action (upper (k:R)) (basisVector i) = basisVector i := by
      ext j
      rw [upper_coord_pow M]
      by_cases e : i = j
      · subst j; rw [ht i hi,one_mul]
      simp [basisVector,Ne.symm e]
    simpa [basisVector,EuclideanSpace.inner_single_left] using
      inner_unipotentProjection_of_fixed M.action k (basisVector i) y f
  have le : (∑ i ∈ t, (b i : ℝ)^2) ≤ ‖w‖^2 * ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Finset.sum_mul]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
        (fun _ _ _ => by positivity))
    apply le_of_eq
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coord i hi,← mul_pow,← norm_mul,show y i * x = b i from row i,Complex.norm_intCast,sq_abs]
  have cp := (co.pow_right 2).of_dvd_right (Nat.gcd_dvd_right χ.conductor (k^2))
  have bound : (χ.conductor.gcd (k^2) : ℝ) * a ≤ χ.conductor := by
    rw [mul_comm]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (cp.mul_dvd_of_dvd_of_dvd dvd (Nat.gcd_dvd_left _ _))
  have pos : (0:ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  calc
    _ ≤ ‖w‖^2 * ‖x‖^2 * a := mul_le_mul_of_nonneg_right le (by positivity)
    _ = ‖w‖^2 * a * ‖x‖^2 := mul_right_comm ..
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h := projected_norm_sq_le_mul M.action χ k v (fixed _) eigen
      apply le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg a))
      rw [mul_assoc,div_mul_eq_mul_div]
      exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one pos).mpr bound)

omit [NeZero N] in
/-- An integral row difference divided by an eigenradical belongs to the
associated diagonal character space when both labels have twist one. -/
theorem CongruenceMatrices.radical_type (χ : DirichletCharacter ℂ N)
    {x : ℂ} (nz : x ≠ 0) (γ : Rˣ → ℂ ≃+* ℂ)
    (act : ∀ u : Rˣ, γ u x = χ u * x)
    (diag : ∀ (u : Rˣ) (i j : L), M.action (inversion R)
      (M.action (diagonal u⁻¹) (basisVector i)) j = γ u (S i j))
    {i j : L} (hi : θ i = 1) (hj : θ j = 1)
    (b : L → ℤ) (row : ∀ l, (S i l - S j l)*x = b l) :
    UpperType M.action χ 1 (basisVector i - basisVector j) := by
  let v := basisVector i - basisVector j
  have eigen (u : Rˣ) : M.action (diagonal u) v = χ u • v := by
    apply (M.action (inversion R)).injective
    ext l
    unfold v
    rw [map_sub,map_sub,map_smul,map_sub,PiLp.sub_apply,PiLp.smul_apply,PiLp.sub_apply,
      M.inversion_coord,M.inversion_coord,smul_eq_mul]
    have p := diag u⁻¹ i l
    have q := diag u⁻¹ j l
    rw [inv_inv] at p q
    rw [p,q,← map_sub]
    have t := congrArg (γ u⁻¹) (row l)
    rw [map_mul,act,map_intCast] at t
    have one : χ (↑u⁻¹:R) * χ (u:R) = 1 := by rw [← map_mul,Units.inv_mul,map_one]
    apply mul_right_cancel₀ nz
    linear_combination χ (u:R)*t - χ (u:R)*row l - γ u⁻¹ (S i l-S j l)*x*one
  refine ⟨?_,eigen⟩
  rw [map_sub,M.upper_fixed_basis 1 i (by simpa using hi),M.upper_fixed_basis 1 j (by simpa using hj)]

include M in
theorem CongruenceMatrices.radical_estimates {d : ℕ} {s : ℤ} {x : ℂ} (sf : Squarefree d)
    (sq : x^2=d*(s:ℂ)^2) (nz : x ≠ 0) (τ : ℂ ≃ₐ[ℚ] ℂ) (flip : τ x = -x)
    (mem : x ∈ ℚ⟮ZMod.stdAddChar (1:R)⟯)
    (γ : Rˣ → ℂ ≃+* ℂ)
    (power : ∀ u, γ u (ZMod.stdAddChar (1:R)) = ZMod.stdAddChar (1:R)^(u:R).val)
    (diag : ∀ (u : Rˣ) (i j : L), M.action (inversion R)
      (M.action (diagonal u⁻¹) (basisVector i)) j = γ u (S i j))
    {i j : L} (ne : i ≠ j) (hi : θ i = 1) (hj : θ j = 1)
    (b : L → ℤ) (row : ∀ l, (S i l - S j l)*x = b l) :
    let F (k : ℕ) := ‖∑ l, (θ l)⁻¹ ^ k * (b l : ℂ)^2‖^2
    (∀ (a k : ℕ), a ∣ fundamentalDiscriminant d → Nat.Coprime a k →
      ∀ t : Finset L, (∀ l ∈ t, θ l ^ k = 1) → (∑ l ∈ t, (b l : ℝ)^2)*a ≤ 2*‖x‖^2) ∧
    F 1 * fundamentalDiscriminant d ≤ 4 * ‖x‖^4 ∧
    ∀ a : ℕ, Odd a → a ∣ d → F 2 * a ≤ 4 * ‖x‖^4 := by
  intro F
  obtain ⟨χ,_,_,dvd,act⟩ := radical_conductor sf sq nz mem τ flip γ power
  let v := basisVector i - basisVector j
  let y := M.action (inversion R) v
  have hv := M.radical_type χ nz γ act diag hi hj b row
  have fixed := hv.upper_fixed
  have eigen := hv.eigen
  have coords (l : L) : y l * x = b l := by
    simp only [y,v,map_sub,PiLp.sub_apply,M.inversion_coord,row]
  have eq (k : ℕ) : F k = ‖inner ℂ (M.action (upper (k:R)) y) y‖^2 * ‖x‖^4 := by
    unfold F
    rw [← moment_coord M y x b coords k,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have size : ‖v‖^2 = 2 := norm_difference ne
  refine ⟨fun a k ha co t ht => ?_,?_,?_⟩
  · rw [← size]
    exact projected_mass M χ v x b fixed eigen coords (ha.trans dvd) co t ht
  · have h := unipotent_moment_bound M.action χ 1 1 1 (by simp) v fixed eigen
    change ‖inner ℂ (M.action (upper 1) y) y‖^2 ≤ _ at h
    rw [size] at h
    simp only [one_pow,Nat.gcd_one_right,Nat.cast_one] at h
    have pos : (0:ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
    have le : (fundamentalDiscriminant d:ℝ) ≤ χ.conductor := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero χ.conductor_ne_zero) dvd
    rw [eq,Nat.cast_one,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have a := mul_le_mul_of_nonneg_left le (sq_nonneg (‖inner ℂ (M.action (upper 1) y) y‖))
    field_simp at h
    linarith
  intro a odd ha
  have dd : d ∣ fundamentalDiscriminant d := by unfold fundamentalDiscriminant; split <;> simp
  have h := second_moment_bound M.action χ odd (ha.trans (dd.trans dvd)) v fixed eigen
  rw [size] at h
  rw [eq,Nat.cast_ofNat,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h.trans_eq (by norm_num)) (by positivity)

include M in
theorem CongruenceMatrices.radical_bounds {d : ℕ} {s : ℤ} {x : ℂ} (sf : Squarefree d)
    (sq : x^2=d*(s:ℂ)^2) (nz : x ≠ 0) (τ : ℂ ≃ₐ[ℚ] ℂ) (flip : τ x = -x)
    (mem : x ∈ ℚ⟮ZMod.stdAddChar (1:R)⟯)
    (γ : Rˣ → ℂ ≃+* ℂ)
    (power : ∀ u, γ u (ZMod.stdAddChar (1:R)) = ZMod.stdAddChar (1:R)^(u:R).val)
    (diag : ∀ (u : Rˣ) (i j : L), M.action (inversion R)
      (M.action (diagonal u⁻¹) (basisVector i)) j = γ u (S i j))
    {i j : L} (ne : i ≠ j) (hi : θ i = 1) (hj : θ j = 1)
    (b : L → ℤ) (row : ∀ l, (S i l - S j l)*x = b l) :
    let F (k : ℕ) := ‖∑ l, (θ l)⁻¹ ^ k * (b l : ℂ)^2‖^2
    F 1 * fundamentalDiscriminant d ≤ 4 * ‖x‖^4 ∧
    ∀ a : ℕ, Odd a → a ∣ d → F 2 * a ≤ 4 * ‖x‖^4 := by
  exact (M.radical_estimates sf sq nz τ flip mem γ power diag ne hi hj b row).2

end CatLib.CongruenceProjection
