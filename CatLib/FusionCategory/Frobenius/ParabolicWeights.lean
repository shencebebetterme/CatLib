/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:06:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParabolicSpectrum

/-! # The weight of the parabolic part of a punctured sphere

The upper bound on ordinary cohomology applies both to an eigenvalue
λ and to 1/(qλ). The bounds coincide on the parabolic part.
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

theorem eigenvalue_of_vector {s : ℂ} {F : End ℂ V} {v : V} (h : F.HasEigenvector s v) :
    F.HasEigenvalue s := End.hasEigenvalue_iff.mpr fun e =>
  h.2 (show v ∈ (⊥ : Submodule ℂ V) from e ▸ (show v ∈ F.eigenspace s from h.1))

omit [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A] in
theorem eigenvalue_inverse {s : ℂ} (h : End.HasEigenvalue (ρ a⁻¹) s) :
    ∃ l, End.HasEigenvalue (ρ a) l ∧ s * l = 1 := by
  obtain ⟨x,hx⟩ := h.exists_hasEigenvector
  have e := End.mem_eigenspace_iff.mp hx.1
  have f : x = s • ρ a x := by
    have m := congrArg (ρ a) e
    rwa [ρ.self_inv_apply,map_smul] at m
  have ne : s ≠ 0 := by
    intro hs
    rw [hs,zero_smul] at f
    exact hx.2 f
  refine ⟨s⁻¹,End.hasEigenvalue_iff.mpr ?_,mul_inv_cancel₀ ne⟩
  have m : ρ a x = s⁻¹ • x := by
    conv_rhs => rw [f,inv_smul_smul₀ ne]
  exact fun k => hx.2 (show x ∈ (⊥ : Submodule ℂ V) from
    k ▸ (show x ∈ _ from End.mem_eigenspace_iff.mpr m))

theorem middleRadius_sq (h : 0 < q) : (q : ℝ) * middleRadius q ^ 2 = 1 := by
  rw [middleRadius,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

theorem middleRadius_lower (h : 0 < q) {x : ℂ} (e : 1 ≤ (q : ℝ) * ‖x‖ ^ 2) :
    middleRadius q ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h : (0 : ℝ) < q)
  rw [middleRadius_sq h]
  exact e

theorem norm_reciprocal {x y : ℂ} (h : (q : ℂ) * x * y = 1)
    (e : (q : ℝ) * ‖y‖^2 ≤ 1) : 1 ≤ (q : ℝ) * ‖x‖^2 := by
  have t := congrArg norm h
  rw [norm_mul,norm_mul,Complex.norm_natCast,norm_one] at t
  calc
    _ = ((q : ℝ) * ‖x‖ * ‖y‖)^2 := by rw [t,one_pow]
    _ = ((q : ℝ) * ‖x‖^2) * ((q : ℝ) * ‖y‖^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) e

namespace NormalInclusion

variable (N : NormalInclusion j) {I : Type} [Finite I] {p ℓ : ℕ} [Fact ℓ.Prime]
    {ι : ℂ ≃+* PadicAlgCl ℓ} (S : SpherePresentation I B p) [T2Space B]
    [FiniteDimensional ℂ V] (P : InvariantForm ρ)
local notation "α" => pull ρ j

include P in
theorem parabolic_weight (hp : ℓ.Coprime p) (hr : 0 < r) (hq : 0 < q)
    (c : PlaceContinuous ι.toRingHom ρ) (f : N.Peripheral a S.punctures q)
    (triv : ∀ x ∈ S.punctures, α (x^r) = 1)
    [FiniteDimensional ℂ (adicH1 ι.toRingHom α)]
    (bound : ∀ z ∈ N.firstRoots c a, (q : ℝ) * ‖z‖ ^ 2 ≤ 1)
    {l : ℂ} {x : adicH1 ι.toRingHom α}
    (hx : x ∈ parabolicClasses ι.toRingHom α S.punctures r)
    (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := ι.toRingHom)
      (c.comp N.continuous) a) l x) : ‖l‖ = middleRadius q := by
  let F := (N.coefficients ρ).h1 (κ := ι.toRingHom) (c.comp N.continuous)
  have u {z} (e : End.HasEigenvalue (F a) z) : (q : ℝ) * ‖z‖ ^ 2 ≤ 1 :=
    bound z ((Polynomial.mem_roots (F a).charpoly_monic.ne_zero).mpr
      ((End.hasEigenvalue_iff_isRoot_charpoly (F a) z).mp e))
  obtain ⟨t,et,h⟩ := eigenvalue_inverse (ρ := F) (a := a)
    (N.reciprocal_eigenvalue S P hp hr c f triv hx ev)
  apply le_antisymm
  · have e : (q : ℝ)^1 * ‖l‖ ^ 2 ≤ 1 := by rw [pow_one]; exact u (eigenvalue_of_vector ev)
    simpa only [pow_one] using middleRadius_pow hq e
  exact middleRadius_lower hq (norm_reciprocal h (u et))

end NormalInclusion

end CatLib.Frobenius.External.Companion
