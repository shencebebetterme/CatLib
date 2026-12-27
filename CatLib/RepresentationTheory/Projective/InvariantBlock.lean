/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:21:00 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.OrbitReciprocity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # Detecting infinite projective image on invariant blocks
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep
open Matrix
variable {k : Type*} [Field k] {G : Type*} [Group G] {ψ : G → G → kˣ}
    (X : ProjectiveRep ψ)

theorem conjugation_pow_apply (g : G) (n : ℕ) (f : Module.End k X.V) (v : X.V) :
    ((X.conjugation X g) ^ n) f ((X.ρ g ^ n) v) = (X.ρ g ^ n) (f v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' (X.ρ g), Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply]
    exact (X.conjugateMap_apply X g _ _).trans (congrArg (X.ρ g) ih)

/-- The conjugation representation detects projective order exactly. -/
theorem conjugation_pow_eq_one_iff (g : G) (n : ℕ) :
    X.conjugation X g ^ n = 1 ↔ ∃ s : k, X.ρ g ^ n = s • (1 : Module.End k X.V) := by
  constructor
  · intro h
    have hc : X.ρ g ^ n ∈ Set.center (Module.End k X.V) := by
      rw [Semigroup.mem_center_iff]
      intro f
      apply LinearMap.ext
      intro x
      have ha := X.conjugation_pow_apply g n f x
      rw [h] at ha
      exact ha
    obtain ⟨s, _, hs⟩ := Module.End.mem_center_iff.mp hc
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have surj : Function.Surjective (X.ρ g ^ n) := by
      clear hs
      induction n with
      | zero => exact Function.surjective_id
      | succ n ih =>
        rw [pow_succ']
        exact (X.ρ_bijective g).surjective.comp ih
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    obtain ⟨v,rfl⟩ := surj x
    rw [X.conjugation_pow_apply]
    simp [hs]

/-- An infinite-order element of the conjugation representation detects infinite image. -/
theorem infinite_image_of_infinite_order (g : G)
    (h : ¬ IsOfFinOrder (X.conjugation X g)) : (Set.range (X.conjugation X)).Infinite := by
  intro hfin
  let ρ := X.conjugation X
  have : Finite (MonoidHom.mrange ρ) := hfin
  have ho : IsOfFinOrder (ρ.mrangeRestrict g) :=
    isOfFinOrder_iff_isUnit.mpr ((Group.isUnit g).map _)
  exact h ((MonoidHom.mrange ρ).subtype.isOfFinOrder ho)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X} {L : (ι → k) →ₗ[k] X.V} {g h : G} {A B : Matrix ι ι k}

/-- The lift of `g` acts by a scalar multiple of `A` on a coordinate block.
The coordinate map need only be injective when detecting projective order. -/
def OnBlock (X : ProjectiveRep ψ) (L : (ι → k) →ₗ[k] X.V) (g : G) (A : Matrix ι ι k) : Prop :=
  ∃ u : kˣ, ∀ x : ι → k, X.ρ g (L x) = (u : k) • L (A *ᵥ x)

namespace OnBlock

omit [DecidableEq ι] in
theorem mul (ha : X.OnBlock L g A) (hb : X.OnBlock L h B) :
    X.OnBlock L (g*h) (A*B) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨(ψ g h)⁻¹ * b * a, fun x => ?_⟩
  apply smul_right_injective X.V (ψ g h).ne_zero
  dsimp only
  rw [← X.ρ_mul_apply, hb, map_smul, ha, mulVec_mulVec, smul_smul, smul_smul]
  simp [← mul_assoc]

theorem isUnit (ha : X.OnBlock L g A) (inj : Function.Injective L) : IsUnit A := by
  obtain ⟨a, ha⟩ := ha
  exact Matrix.mulVec_injective_iff_isUnit.mp fun x y e =>
    inj ((X.ρ_bijective g).injective (by rw [ha, ha, e]))

theorem inv (ha : X.OnBlock L g A) (inj : Function.Injective L) :
    X.OnBlock L g⁻¹ A⁻¹ := by
  have hu := ha.isUnit inj
  obtain ⟨a, ha⟩ := ha
  refine ⟨a⁻¹ * ψ g⁻¹ g, fun x => ?_⟩
  have hh := X.ρ_mul_apply g⁻¹ g (L (A⁻¹ *ᵥ x))
  rw [ha, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hu),
    one_mulVec, map_smul, inv_mul_cancel, X.ρ_one_apply] at hh
  rw [Units.val_mul, ← smul_smul, ← hh, smul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul]

theorem pow (ha : X.OnBlock L g A) (n : ℕ) : X.OnBlock L (g^n) (A^n) := by
  induction n with
  | zero => exact ⟨1, fun x => by simp⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul ha

theorem infinite_order (ha : X.OnBlock L g A) (inj : Function.Injective L)
    (h : ∀ n : ℕ, 0 < n → ∀ s : k, A ^ n ≠ s • (1 : Matrix ι ι k)) :
    ¬ IsOfFinOrder (X.conjugation X g) := by
  intro hfin
  obtain ⟨n,hn,he⟩ := hfin.exists_pow_eq_one
  rw [← map_pow] at he
  obtain ⟨a, ha⟩ := ha.pow n
  obtain ⟨s, hs⟩ := (X.conjugation_pow_eq_one_iff (g^n) 1).mp (by simpa using he)
  rw [pow_one] at hs
  apply h n hn ((a:k)⁻¹ * s)
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => inj ?_
  change L ((A ^ n) *ᵥ x) = L ((_ • (1 : Matrix ι ι k)) *ᵥ x)
  have hx := ha x
  rw [hs, LinearMap.smul_apply, Module.End.one_apply] at hx
  rw [smul_mulVec, one_mulVec, map_smul, ← smul_smul, hx, inv_smul_smul₀ a.ne_zero]

theorem infinite_image (ha : X.OnBlock L g A) (inj : Function.Injective L)
    (h : ∀ n : ℕ, 0 < n → ∀ s : k, A ^ n ≠ s • (1 : Matrix ι ι k)) :
    (Set.range (X.conjugation X)).Infinite := by
  exact X.infinite_image_of_infinite_order g (ha.infinite_order inj h)

end OnBlock

end CatLib.ProjectiveRep
