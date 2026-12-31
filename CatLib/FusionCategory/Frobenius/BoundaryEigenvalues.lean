/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:09:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusMap

/-! # The boundary has smaller eigenvalues

At a meridian x with trivial action of its r-th power, the value of a
cocycle on x^r is independent of coboundaries. An eigenclass of
eigenvalue λ with nonzero value here forces qλ to be a local eigenvalue.
If these have norm one then λ is strictly below the middle weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [CompactSpace B]
    [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
    {j : B →* A} {ρ : Representation ℂ A V} {D : Set B} {q r : ℕ} {a : A}

theorem middleRadius_gt_of_mul_le (h : 1 < q) {l : ℂ} (e : ‖(q : ℂ) * l‖ ≤ 1) :
    ‖l‖ < middleRadius q := by
  have p := Nat.zero_lt_of_lt h
  rw [norm_mul,Complex.norm_natCast] at e
  have m : (1 : ℝ) < q := by exact_mod_cast h
  have a : (q : ℝ) * ‖l‖ ^ 2 < 1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg q)
    rw [mul_one]
    calc
      _ = (q * ‖l‖ : ℝ)^2 := by ring
      _ ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (by positivity) e _
      _ < _ := by rw [one_pow]; exact m
  have b : ‖l‖ ^ 2 < middleRadius q ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg q)
    rw [middleRadius_sq p]
    exact a
  exact lt_of_pow_lt_pow_left₀ 2 (middleRadius_pos p).le b

theorem middleRadius_gt_one_div (h : 1 < q) {l : ℂ} (e : ‖(q : ℂ) * l‖ = 1) :
    ‖l‖ < middleRadius q :=
  middleRadius_gt_of_mul_le h e.le

namespace NormalInclusion

variable (N : NormalInclusion j)
local notation "α" => pull ρ j

theorem value_eigenvector (c : PlaceContinuous κ ρ) {z : adicCocycles κ α}
    {l : ℂ} (h : (N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a (mkClass κ α z) =
      l • mkClass κ α z) {x : B} (triv : α (x^r) = 1)
    {b : B} (e : N.action a x = b * x ^ q * b⁻¹) (u : eval (x^r) z ≠ 0) :
    End.HasEigenvector (ρ ((j b)⁻¹ * a)) ((q : ℂ) * l) (eval (x^r) z) := by
  rw [CoefficientAction.h1_class,← map_smul] at h
  obtain ⟨v,hv⟩ := representatives h
  have w := hv (N.action a (x^r))
  have k : α (N.action a (x^r)) = 1 := by
    change ρ (j _) = 1
    change ρ (j (x^r)) = 1 at triv
    rw [N.conjugate,map_mul,map_mul,triv,mul_one,← map_mul,mul_inv_cancel,map_one]
  rw [CoefficientAction.z1_apply,coefficients_act,← MulAut.mul_apply,← map_mul,inv_mul_cancel,
    map_one,k,End.one_apply,sub_self,add_zero,map_smul,map_pow (N.action a),e,
    eval_power_conjugate z triv,smul_smul,mul_comm l] at w
  refine ⟨End.mem_eigenspace_iff.mpr ?_,u⟩
  rw [map_mul,End.mul_apply]
  change ρ a (eval (x^r) z) = _ • ρ (j b) _ at w
  rw [w,map_smul,ρ.inv_self_apply]

theorem kills_of_weight [FiniteDimensional ℂ V] (c : PlaceContinuous κ ρ)
    (hq : 1 < q) (triv : ∀ x ∈ D, α (x^r) = 1)
    (localFrob : ∀ x ∈ D, ∃ b : B, N.action a x = b * x^q * b⁻¹ ∧ PureAt ρ ((j b)⁻¹ * a))
    {l : ℂ} {z : adicCocycles κ α} (large : middleRadius q ≤ ‖l‖)
    (e : (N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a (mkClass κ α z) =
      l • mkClass κ α z) : KillsPowers D r z := by
  intro x m
  obtain ⟨b,hb,u⟩ := localFrob x m
  by_contra ne
  have ev := N.value_eigenvector c e (triv _ m) hb ne
  have eq := u _ ((Polynomial.mem_roots (ρ _).charpoly_monic.ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (eigenvalue_of_vector ev)))
  exact large.not_gt (middleRadius_gt_one_div hq eq)

end NormalInclusion

end CatLib.Frobenius.External.Companion
