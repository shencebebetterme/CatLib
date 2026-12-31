/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:07:11 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PhaseNormalization

/-! # Two dense sets of points on the character group

The arithmetic samples and the torsion specializations both detect
every nonzero element of one integral domain. Sequences with strictly
expanding logarithms specialize to roots of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "K" => PadicAlgCl ℓ
variable {u v : Samples} {f g : ℕ → ℂˣ}


variable (κ)

abbrev Coordinates := MonoidAlgebra ℂ (phases κ)
abbrev Character := phases κ →* Roots

theorem domain : IsDomain (Coordinates κ) := inferInstance

def orbit : Coordinates κ →ₐ[ℂ] Samples := MonoidAlgebra.lift ℂ _ _ (sample κ)

def twist : phases κ →* (Character κ → ℂ) where
  toFun f χ := (offset κ f : ℂ) * ((χ f).val : ℂ)
  map_one' := funext fun χ => by simp
  map_mul' f g := funext fun χ => by
    simp only [map_mul,Units.val_mul,Subgroup.coe_mul,Pi.mul_apply]
    ring

def finitePoints : Coordinates κ →ₐ[ℂ] (Character κ → ℂ) :=
  MonoidAlgebra.lift ℂ _ _ (twist κ)

theorem lift_injective {I G : Type*} [Monoid G] (F : G →* (I → ℂ))
    (p : LinearIndependent ℂ F) : Injective (MonoidAlgebra.lift ℂ _ _ F) := by
  intro x y e
  apply MonoidAlgebra.ext
  apply p.finsuppLinearCombination_injective
  simpa only [Finsupp.linearCombination_apply,MonoidAlgebra.lift_apply] using e

theorem orbit_injective : Injective (orbit κ) := lift_injective _ (sample_independent κ)

theorem points_injective : Injective (finitePoints κ) :=
  lift_injective _ (independent_characters.units_smul (offset κ))

def atTime (j : ℕ) : Coordinates κ →ₐ[ℂ] ℂ := (Pi.evalAlgHom _ _ j).comp (orbit κ)

def atRoots (χ : Character κ) : Coordinates κ →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom _ _ χ).comp (finitePoints κ)

theorem simultaneous {a : Coordinates κ} (h : a ≠ 0) :
    (∃ j, atTime κ j a ≠ 0) ∧ (∃ χ, atRoots κ χ a ≠ 0) := by
  constructor
  · by_contra! hz
    exact h (orbit_injective κ (by rw [map_zero]; exact funext hz))
  · by_contra! hz
    exact h (points_injective κ (by rw [map_zero]; exact funext hz))

variable {κ}

theorem phase_point (h : Phase κ u) : ∃ a : Coordinates κ, ∀ j, atTime κ j a = u j := by
  let f : phases κ := ⟨fun j => Units.mk0 (u j) (h.near j).ne,h⟩
  refine ⟨MonoidAlgebra.of _ _ f,fun j => ?_⟩
  change (MonoidAlgebra.lift ℂ _ _ (sample κ) (MonoidAlgebra.of _ _ f)) j = _
  rw [MonoidAlgebra.lift_of]
  rfl

theorem expanding_point (h : Expanding κ u) :
    ∃ a : Coordinates κ, (∀ j, atTime κ j a = u j) ∧
      ∀ χ, IsOfFinOrder (atRoots κ χ a) := by
  let f : expanding κ := ⟨fun j => Units.mk0 (u j) (h.near j).ne,h⟩
  refine ⟨MonoidAlgebra.single (normalize κ f) (f.val 0 : ℂ),?_,?_⟩
  · intro j
    change (MonoidAlgebra.lift ℂ _ _ (sample κ) (MonoidAlgebra.single _ _)) j = _
    rw [MonoidAlgebra.lift_single,Pi.smul_apply,smul_eq_mul,normalized,
      mul_div_cancel₀ _ (f.val 0).ne_zero]
    rfl
  · intro χ
    let z := χ (normalize κ f)
    change IsOfFinOrder ((MonoidAlgebra.lift ℂ _ _ (twist κ) (MonoidAlgebra.single _ _)) χ)
    rw [MonoidAlgebra.lift_single,Pi.smul_apply,smul_eq_mul]
    change IsOfFinOrder ((f.val 0 : ℂ) * ((offset κ (normalize κ f) : ℂ) * (z.val : ℂ)))
    rw [← mul_assoc,offset_eq,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
    obtain ⟨n,t,r⟩ := IsOfFinOrder.exists_pow_eq_one (show IsOfFinOrder z.val from z.property)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,t,by rw [← Units.val_pow_eq_pow_val,r,Units.val_one]⟩

theorem expanding_specialization {a : Coordinates κ} (h : Expanding κ (orbit κ a))
    (χ : Character κ) : IsOfFinOrder (atRoots κ χ a) := by
  obtain ⟨b,e,t⟩ := expanding_point h
  rw [← orbit_injective κ (show orbit κ b = orbit κ a from funext e)]
  exact t χ

end CatLib.Frobenius.Growth.Torus
