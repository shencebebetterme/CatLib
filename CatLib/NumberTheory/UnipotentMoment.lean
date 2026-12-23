/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:52:11 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection

/-! # Conductor bounds for moments of a unipotent orbit -/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace
variable {N : ℕ} [NeZero N]
local notation "R" => ZMod N

private theorem change_chart {A : Type*} [CommRing A] (a b c : A) (h : a*b*c=a) :
    lower (-a) * (upper b * lower (-c)) =
      (upper b * lower (-c)) * upper (a*b^2) := by
  apply Subtype.ext
  change !![1,0;-a,1] * (!![1,b;0,1] * !![1,0;-c,1]) =
    (!![1,b;0,1] * !![1,0;-c,1]) * !![1,a*b^2;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination -(b^2)*h
  · linear_combination -h
  · linear_combination -b*h

private theorem swap {A : Type*} [CommRing A] (a : A) :
    upper a * inversion A = inversion A * lower (-a) := by
  apply Subtype.ext
  change !![1,a;0,1] * !![0,-1;1,0] = !![0,-1;1,0] * !![1,0;-a,1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V))

/-- A partial inverse of the moment order suffices. The discarded primes
can be confined to the common prime factors of the order and the level. -/
theorem unipotent_moment_bound (χ : DirichletCharacter ℂ N) (k : ℕ) (l q : R)
    (partialInv : (k:R)*q*l=k) (v : V)
    (fixed : ∀ a : R, ρ (upper a) v=v)
    (eigen : ∀ u : Rˣ, ρ (diagonal u) v=χ u • v) :
    let y := ρ (inversion R) v
    ‖inner ℂ (ρ (upper l) y) y‖^2 ≤
      ‖v‖^2 * (‖v‖^2 * ((χ.conductor.gcd (k^2):ℝ) / χ.conductor)) := by
  intro y
  let g := upper q * lower (-l)
  let w := ρ (inversion R) (ρ g v)
  have fix : ρ (upper (k:R)) w = w := by
    have e : upper (k:R) * (inversion R * g) = (inversion R * g) * upper ((k:R)*q^2) := by
      rw [← mul_assoc,swap,mul_assoc,show lower (-(k:R))*g=g*upper ((k:R)*q^2)
        from change_chart _ _ _ partialInv,← mul_assoc]
    have p := congrArg (fun t => ρ t v) e
    simpa only [map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply,fixed] using p
  have eq : inner ℂ (ρ (upper l) y) y = inner ℂ w y := by
    have s := congrArg (fun t => ρ t v) (swap l)
    simp only [map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply] at s
    unfold w g y
    rw [s,(ρ _).inner_map_map,(ρ _).inner_map_map,map_mul,LinearIsometryEquiv.coe_mul,
      Function.comp_apply]
    simpa only [fixed] using ((ρ (upper q)).inner_map_map (ρ (lower (-l)) v) v).symm
  rw [eq]
  have b := inversion_coefficient_sq_le ρ χ k v w (fixed _) fix eigen
  rwa [show ‖w‖ = ‖v‖ by simp [w]] at b

/-- An odd divisor of the conductor controls the second moment even
when squaring is not a Galois operation at level N. -/
theorem second_moment_bound (χ : DirichletCharacter ℂ N) {d : ℕ}
    (odd : Odd d) (dvd : d ∣ χ.conductor) (v : V)
    (fixed : ∀ a : R, ρ (upper a) v=v)
    (eigen : ∀ u : Rˣ, ρ (diagonal u) v=χ u • v) :
    let y := ρ (inversion R) v
    ‖inner ℂ (ρ (upper 2) y) y‖^2 * d ≤ ‖v‖^2 * ‖v‖^2 := by
  intro y
  obtain ⟨a,b,⟨j,hj⟩,size⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  let k := 2^a
  have eq : (k:R) * b = 0 := by rw [← Nat.cast_mul,show k*b=N from size.symm,ZMod.natCast_self]
  have P : (k:R)*((j:R)+1)*2 = k := by
    rw [hj] at eq
    push_cast at eq
    linear_combination eq
  have bd := unipotent_moment_bound ρ χ k _ _ P v fixed eigen
  have cp : Nat.Coprime d (χ.conductor.gcd (k^2)) :=
    ((Nat.coprime_two_right.mpr odd).pow_right a |>.pow_right 2).of_dvd_right
      (Nat.gcd_dvd_right _ _)
  have le : (χ.conductor.gcd (k^2) : ℝ) * d ≤ χ.conductor := by
    rw [mul_comm]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (cp.mul_dvd_of_dvd_of_dvd dvd (Nat.gcd_dvd_left _ _))
  have pos : 0 < (χ.conductor:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg d)
    _ = ‖v‖^2 * ‖v‖^2 * ((χ.conductor.gcd (k^2) : ℝ) * d / χ.conductor) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one pos).mpr le)

end CatLib.CongruenceProjection
