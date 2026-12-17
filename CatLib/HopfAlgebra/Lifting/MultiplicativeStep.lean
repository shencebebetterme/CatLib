/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:17:56 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Congruence

/-! # Lifting a multiplicative map by one power of the uniformizer

Associativity implies the Hochschild cocycle equation for the divided
multiplicativity defect. Solving it in the special fiber gives the
correction. The target algebra need not be commutative.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R k A H B D : Type*} [CommRing R] [Field k] [Ring A] [Algebra R A]
  [Ring H] [HopfAlgebra k H] [Ring B] [Algebra R B] [Ring D] [Algebra k D]
  {π : R →+* k} {t w : R}

/-- The multiplicativity defect as a linear map on the tensor square. -/
def mulDefect (d : A →ₗ[R] B) : A ⊗[R] A →ₗ[R] B :=
  d ∘ₗ LinearMap.mul' R A - LinearMap.mul' R B ∘ₗ TensorProduct.map d d

theorem mulDefect_tmul (d : A →ₗ[R] B) (x y : A) :
    mulDefect d (x ⊗ₜ[R] y) = d (x*y) - d x * d y := rfl

theorem MultiplicativeMod.divide {d : A →ₗ[R] B} (h : MultiplicativeMod w d)
    (r : Reduction π A H) :
    ∃ G : A ⊗[R] A →ₗ[R] B, ∀ x y, d (x*y) - d x * d y = w • G (x ⊗ₜ[R] y) := by
  have e (z : A ⊗[R] A) : ∃ b, mulDefect d z = w • b := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨a',ha'⟩ := ha
      obtain ⟨b',hb'⟩ := hb
      exact ⟨a'+b', by rw [map_add,ha',hb',smul_add]⟩
    | tmul x y => exact h x y
  obtain ⟨G,hG⟩ := (r.tensor r).divide w (mulDefect d) e
  exact ⟨G, fun x y => hG (x ⊗ₜ[R] y)⟩

theorem perturb_congruent (d v : A →ₗ[R] B) (w : R) (x : A) :
    Congruent w ((d + w • v) x) (d x) :=
  ⟨v x, by simp⟩

theorem Residue.zero_of_dvd (h : Residue π t) (hw : t ∣ w) : π w = 0 :=
  (h.kernel _).mpr hw

variable {s : Reduction π B D}

theorem perturb_multiplicative (h : Residue π t) (hw : t ∣ w)
    {d V : A →ₗ[R] B} (correct : ∀ x y, ∃ b, d (x*y) - d x * d y = w • b ∧
      s.f (b + V (x*y) - d x * V y - V x * d y) = 0) :
    MultiplicativeMod (w*t) (d + w • V) := by
  intro x y
  obtain ⟨b,hb,hc⟩ := correct x y
  have e : s.f (b + V (x*y) - d x * V y - V x * d y - w • (V x * V y)) = 0 := by
    rw [map_sub, hc, map_smulₛₗ, h.zero_of_dvd hw, zero_smul, sub_self]
  obtain ⟨z,hz⟩ := (s.kernel h _).mp e
  refine ⟨z, ?_⟩
  rw [mul_smul, ← hz]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, add_mul, mul_add,
    mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, ← hb]
  abel

variable {r : Reduction π A H}
  (hr : ∀ x y, r.f (x*y) = r.f x * r.f y)
  (hs : ∀ x y, s.f (x*y) = s.f x * s.f y)
  (h : Residue π t) (hw : t ∣ w)
  {ρ : H →ₐ[k] D} {d : A →ₗ[R] B} (hd : ∀ x, s.f (d x) = ρ (r.f x))

include hr hs h hw hd in
theorem perturb_derivation (hm : MultiplicativeMod (w*t) d) (V : A →ₗ[R] B)
    (v : H →ₗ[k] D) (hv : ∀ x, s.f (V x) = v (r.f x))
    (der : ∀ x y, v (x*y) = ρ x * v y + v x * ρ y) :
    MultiplicativeMod (w*t) (d + w • V) := by
  apply perturb_multiplicative (s := s) h hw
  intro x y
  obtain ⟨b,hb⟩ := hm x y
  refine ⟨t • b, hb.trans (mul_smul _ _ _), ?_⟩
  rw [map_sub,map_sub,map_add,map_smulₛₗ,h.zero_of_dvd (dvd_refl t),zero_smul,
    zero_add,hs,hs,hd,hd,hv,hv,hv,hr,der]
  abel

variable [IsDomain R] [IsTorsionFree R B] [FiniteDimensional k H] [IsSemisimpleRing H]

include hr hs h hw hd in
/-- Lift multiplicativity to the next order. -/
theorem multiplicative_step (nw : w ≠ 0) (hm : MultiplicativeMod w d) :
    ∃ g : A →ₗ[R] B, MultiplicativeMod (w*t) g ∧ ∀ x, Congruent w (g x) (d x) := by
  obtain ⟨G, hG⟩ := hm.divide r
  obtain ⟨u, hu⟩ := (r.tensor r).descend s G
  have closed (x y z : A) :
      G ((x*y) ⊗ₜ[R] z) = d x * G (y ⊗ₜ[R] z) + G (x ⊗ₜ[R] (y*z)) - G (x ⊗ₜ[R] y) * d z := by
    rw [← smul_right_inj nw]
    rw [smul_sub, smul_add, ← mul_smul_comm, ← smul_mul_assoc _ _ (d z)]
    simp only [← hG, mul_assoc, mul_sub, sub_mul]
    abel
  have cocycle (x y z : H) :
      u ((x*y) ⊗ₜ[k] z) = ρ x * u (y ⊗ₜ[k] z) + u (x ⊗ₜ[k] (y*z)) - u (x ⊗ₜ[k] y) * ρ z := by
    obtain ⟨x,rfl⟩ := r.surjective h x
    obtain ⟨y,rfl⟩ := r.surjective h y
    obtain ⟨z,rfl⟩ := r.surjective h z
    simp only [← hr, ← Reduction.tensor_tmul, hu, closed, map_sub, map_add, hs, hd]
  obtain ⟨v,hv⟩ := cocycle_boundary ρ (TensorProduct.curry u) cocycle
  obtain ⟨V,hV⟩ := r.lift s h v
  refine ⟨d + w • V, perturb_multiplicative (s := s) h hw ?_, perturb_congruent _ _ _⟩
  intro x y
  refine ⟨G (x ⊗ₜ[R] y), hG _ _, ?_⟩
  rw [map_sub,map_sub,map_add,← hu,Reduction.tensor_tmul,hs,hs,hd,hd,hV,hV,hV,hr,
    show u (r.f x ⊗ₜ[k] r.f y) = _ from hv (r.f x) (r.f y)]
  abel

end CatLib.HopfLifting
