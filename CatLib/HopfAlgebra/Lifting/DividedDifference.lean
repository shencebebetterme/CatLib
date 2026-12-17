/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:19:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.MultiplicativeStep
public import CatLib.HopfAlgebra.Lifting.ReducingTensors

/-! # The divided difference of two multiplicative maps

When two algebra maps agree to a specified order, reduction of
their divided difference gives a derivation. We use this for the two
iterated coproducts and later for uniqueness of the counit.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {R k A H B D : Type*} [CommRing R] [Field k] [Ring A] [Algebra R A]
  [Ring H] [Algebra k H] [Ring B] [Algebra R B] [Ring D] [Algebra k D]
  {π : R →+* k} {t w : R}

theorem divided_derivation [IsDomain R] [IsTorsionFree R B]
    {r : Reduction π A H} {s : Reduction π B D}
    (hr : ∀ x y, r.f (x*y) = r.f x * r.f y) (hs : ∀ x y, s.f (x*y) = s.f x * s.f y)
    (h : Residue π t) (nw : w ≠ 0) {f g F : A →ₗ[R] B}
    (hf : MultiplicativeMod (w*t) f) (hg : MultiplicativeMod (w*t) g)
    (diff : ∀ x, f x - g x = w • F x)
    {ρ : H → D} (rf : ∀ x, s.f (f x) = ρ (r.f x)) (rg : ∀ x, s.f (g x) = ρ (r.f x))
    {u : H →ₗ[k] D} (hu : ∀ x, u (r.f x) = s.f (F x)) (x y : H) :
    u (x*y) = ρ x * u y + u x * ρ y := by
  obtain ⟨x,rfl⟩ := r.surjective h x
  obtain ⟨y,rfl⟩ := r.surjective h y
  obtain ⟨b,hb⟩ := hf x y
  obtain ⟨c,hc⟩ := hg x y
  have e : F (x*y) = f x * F y + F x * g y + t • (b-c) := by
    rw [← smul_right_inj nw, smul_add, smul_add, ← mul_smul_comm,
      ← smul_mul_assoc _ _ (g y), ← diff, ← diff, ← diff, ← mul_smul,
      smul_sub, ← hb, ← hc, mul_sub, sub_mul]
    abel
  rw [← hr, hu, hu, hu, e, map_add, map_add, hs, hs, rf, rg,
    map_smulₛₗ, h.zero_of_dvd (dvd_refl t), zero_smul, add_zero]

local notation "A₂" => A ⊗[R] A
local notation "A₃" => (A₂) ⊗[R] A

theorem defect_perturb (d v : A →ₗ[R] A₂) (w : R) (x : A) :
    defect (d + w • v) x = defect d x + w • (variation d v x + w • defect v x) := by
  simp only [defect_apply, variation, splitLast, LinearMap.comp_apply,
    LinearMap.lTensor_add, LinearMap.rTensor_add, LinearMap.lTensor_smul,
    LinearMap.rTensor_smul, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, smul_sub, smul_add]
  abel

theorem pentagon_smul (d : A →ₗ[R] A₂) (F : A →ₗ[R] A₃) (w : R) (x : A) :
    pentagon d (w • F) x = w • pentagon d F x := by
  simp only [pentagon, insertThree, LinearMap.comp_apply, LinearMap.lTensor_smul,
    LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, smul_add, smul_sub]

theorem pentagon_divided [IsDomain R] [IsTorsionFree R ((A₃) ⊗[R] A)]
    {d : A →ₗ[R] A₂} {F : A →ₗ[R] A₃} (nw : w ≠ 0)
    (h : ∀ x, defect d x = w • F x) (x : A) : pentagon d F x = 0 := by
  have e : defect d = w • F := LinearMap.ext h
  rw [← smul_eq_zero_iff_right nw, ← pentagon_smul, ← e, pentagon_defect]

end CatLib.HopfLifting
