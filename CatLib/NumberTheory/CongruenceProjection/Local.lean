/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:29:00 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # Local congruence projections

For a joint bound on modular inversion and the squared-twist word (Palcoux,
*Grothendieck rings of rank 5*, Lemma 5.2), we use orthogonal splitting by
the depth of lower-unipotent invariants. Above the conductor, the projection
preserves the upper-unipotent invariants and the diagonal character.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N]
local notation "R" => ZMod N

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V))
local notation "S" => inversion R

section Identities
variable {A : Type*} [CommRing A]

theorem lower_inversion (a : A) :
    lower a * inversion A = inversion A * upper (-a) := by
  apply Subtype.ext
  change !![1,0;_,1] * !![0,-1;1,0] = !![0,-1;1,0] * !![1,_;0,1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem inversion_sq :
    inversion A * inversion A = diagonal (-1 : Aˣ) := by
  apply Subtype.ext
  change !![0,-1;1,0] * !![0,-1;1,0] = !![_,0;0,_]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem diagonal_lower (u : Aˣ) (a : A) :
    diagonal u * lower a = lower (a * (↑u⁻¹:A)^2) * diagonal u := by
  apply Subtype.ext
  change !![_,0;0,_] * !![1,0;_,1] = !![1,0;_,1] * !![_,0;0,_]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -a*(↑u⁻¹:A)*(u.inv_mul)

theorem upper_lower (a b : A) (u : Aˣ) (hu : (u:A) = 1 + a*b) :
    upper a * lower b = lower (b * (↑u⁻¹:A)) * diagonal u * upper (a * (↑u⁻¹:A)) := by
  have g := gauss_decomposition (a*(u:A)) (b*(↑u⁻¹:A)) u (by
    rw [mul_mul_mul_comm, u.mul_inv, mul_one, ← hu])
  simpa only [sq, ← mul_assoc, Units.mul_inv_cancel_right, Units.inv_mul_cancel_right] using g

end Identities

omit [NeZero N] in
/-- A character is trivial on the principal congruence subgroup at its
conductor (written multiplicatively). -/
theorem character_one (χ : DirichletCharacter ℂ N) {d : ℕ} (hd : χ.conductor ∣ d)
    (u : Rˣ) (x : R) (hu : (u:R) = 1 + d*x) : χ u = 1 := by
  have red : ZMod.unitsMap χ.conductor_dvd_level u = 1 := by
    apply Units.ext
    change ZMod.castHom χ.conductor_dvd_level (ZMod χ.conductor) (u : R) = 1
    rw [hu, map_add, map_one, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff ..).mpr hd,
      zero_mul, add_zero]
  have he := congrArg (fun ψ : DirichletCharacter ℂ N => ψ u) χ.changeLevel_primitiveCharacter
  rw [← he]
  simp only [DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    red, map_one, Units.val_one]

theorem lowerProjection_pythagoras (k : ℕ) (v : V) :
    ‖lowerProjection ρ k v‖^2 + ‖v - lowerProjection ρ k v‖^2 = ‖v‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),
    ← lowerProjection_inner_of_fixed ρ k _ _ (lowerProjection_fixed ρ k v),
    inner_self_eq_norm_sq]
  ring

theorem lowerProjection_norm_le (k : ℕ) (v : V) :
    ‖lowerProjection ρ k v‖ ≤ ‖v‖ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (lowerProjection_pythagoras ρ k v)) (norm_nonneg _)

theorem inner_lowerProjection_of_fixed (k : ℕ) (v w : V)
    (fixed : ∀ t : R, ρ (lower ((k:R)*t)) v = v) :
    inner ℂ v (lowerProjection ρ k w) = inner ℂ v w := by
  rw [← inner_conj_symm, lowerProjection_inner_of_fixed ρ k _ _ fixed, inner_conj_symm]

theorem lowerProjection_diagonal (k : ℕ) (v : V) (u : Rˣ) :
    ρ (diagonal u) (lowerProjection ρ k v) = lowerProjection ρ k (ρ (diagonal u) v) := by
  let F := fun t : R => ρ (lower ((k:R)*t)) (ρ (diagonal u) v)
  let e := Units.mulRight ((u⁻¹)^2)
  have eq (t : R) : ρ (diagonal u) (ρ (lower ((k:R)*t)) v) = F (e t) := by
    change ρ (diagonal u) (ρ (lower ((k:R)*t)) v) =
      ρ (lower ((k:R) * (t * (↑((u⁻¹)^2):R)))) (ρ (diagonal u) v)
    rw [Units.val_pow_eq_pow_val, ← mul_assoc]
    simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] using
      congrArg (fun g : SL(2,R) => ρ g v) (diagonal_lower u ((k:R)*t))
  unfold lowerProjection
  rw [map_smul, map_sum]
  simp_rw [eq]
  rw [Equiv.sum_comp e F]

theorem lowerProjection_eigen (χ : DirichletCharacter ℂ N) (k : ℕ) (v : V)
    (eigen : ∀ u : Rˣ, ρ (diagonal u) v = χ u • v) (u : Rˣ) :
    ρ (diagonal u) (lowerProjection ρ k v) = χ u • lowerProjection ρ k v := by
  rw [lowerProjection_diagonal, eigen]
  simp only [lowerProjection, map_smul, ← Finset.smul_sum]
  rw [smul_comm]

/-- Upper invariance survives projection at any depth above the conductor
contained in the Jacobson radical. -/
theorem lowerProjection_upper (χ : DirichletCharacter ℂ N) (k d : ℕ) (v : V)
    (hd : χ.conductor ∣ d) (nil : IsNilpotent (d:R))
    (fixed : ρ (upper (k:R)) v = v)
    (eigen : ∀ u : Rˣ, ρ (diagonal u) v = χ u • v) :
    ρ (upper (k:R)) (lowerProjection ρ d v) = lowerProjection ρ d v := by
  let w := lowerProjection ρ d v
  let g := ρ (upper (k:R))
  have eq (t : R) : inner ℂ w (g (ρ (lower ((d:R)*t)) v)) =
      inner ℂ w (ρ (lower ((d:R)*t)) v) := by
    have hnil : IsNilpotent ((k:R)*((d:R)*t)) := by
      obtain ⟨m, hm⟩ := nil
      exact ⟨m, by rw [mul_pow, mul_pow, hm, zero_mul, mul_zero]⟩
    let u := hnil.isUnit_one_add.unit
    have hu : (u:R) = 1 + (k:R)*((d:R)*t) := hnil.isUnit_one_add.unit_spec
    have hc := character_one χ hd u ((k:R)*t) (by rw [hu]; ring)
    have eq := congrArg (fun h : SL(2,R) => ρ h v) (upper_lower _ _ u hu)
    simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, eigen,
      upper_fixed_all ρ k v fixed, hc, one_smul, mul_assoc] at eq
    have aux (s : R) : inner ℂ w (ρ (lower ((d:R)*s)) v) = inner ℂ w v := by
      have h := (ρ (lower ((d:R)*s))).inner_map_map w v
      rw [show ρ (lower ((d:R)*s)) w = w from lowerProjection_fixed ρ d v s] at h
      exact h
    rw [show g _ = _ from eq, aux, aux]
  have he : inner ℂ w (g w) = inner ℂ w w := by
    change inner ℂ w (g (lowerProjection ρ d v)) = inner ℂ w (lowerProjection ρ d v)
    simp only [lowerProjection, map_smul, map_sum, inner_smul_right, inner_sum, eq]
  apply Eq.symm
  change w = g w
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ), he, inner_self_eq_norm_sq, g.norm_map]
  ring

end CatLib.CongruenceProjection
