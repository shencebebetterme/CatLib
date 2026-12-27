/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:50:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CharacterTwist
public import CatLib.FusionCategory.Symmetric.ParityGrading

/-! # Sign grading of an involutive invertible

The double braiding with an involutive object is a parity. When its twist
is minus one the two lifted characters satisfy the spin twist condition.
No positivity or self-braiding assumption is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorIdentityAut FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {f : C} (hs : Nonempty (f ⊗ f ≅ 𝟙_ C))

/-- Involutivity of the invertible makes its monodromy a tensor involution. -/
def monodromyParity : Parity C :=
  let hf : IsTensorInvertible f := ⟨f, hs, hs⟩
  { app := (ofInvertible hf).app
    natural := (ofInvertible hf).naturality
    tensor := (ofInvertible hf).app_tensor
    square := fun X => by
      rw [← mul_app, ← ofInvertible_tensor, ofInvertible_congr _ isTensorInvertible_unit hs.some,
        (ofInvertible_eq_one_iff _).mpr (fun Y _ => Centralizes.unit_left Y), one_app] }

end

namespace monodromyParity

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
  {f : C} (hs : Nonempty (f ⊗ f ≅ 𝟙_ C))
local notation "γ" => Parity.grading k (monodromyParity hs)

/-- The degree is the monodromy sign. -/
theorem braiding {g : ℤˣ} {X : C} (hx : (γ).component k C g X) :
    (doubleBraiding f X).hom = ((g : ℤ) : k) • 𝟙 (f ⊗ X) := by
  have hf : IsTensorInvertible f := ⟨f, hs, hs⟩
  rw [← ofInvertible_spec hf]
  change f ◁ (monodromyParity hs).app X = _
  rw [Parity.app_of_component k _ hx, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]

include hs in
/-- The sign is unique on each simple representative. -/
theorem existsUnique_sign (i : SimpleClass C) :
    ∃! a : ℤˣ, (doubleBraiding f i.rep).hom = ((a : ℤ) : k) • 𝟙 (f ⊗ i.rep) := by
  have hb := braiding k hs (((γ).component_simple_rep _ i).mpr rfl)
  refine ⟨_, hb, fun a ha => ?_⟩
  have hf : IsTensorInvertible f := ⟨f, hs, hs⟩
  let := hf.isEquivalence_tensorLeft
  let : Simple (f ⊗ i.rep) := simple_obj (tensorLeft f) i.rep
  exact Units.ext (Int.cast_injective (smul_left_injective k (id_nonzero (f ⊗ i.rep))
    (ha.symm.trans hb)))

/-- A twist of minus one realizes the sign grading with characteristic element minus one. -/
theorem character_twist (nd : IsMugerNondegenerate C) (r : RibbonStructure C)
    (ht : r.θ.hom.app f = (-1 : k) • 𝟙 f) (χ : ℤˣ →* kˣ) :
    r.θ.hom.app ((γ).characterObject nd χ) =
      (χ (-1) : k) • 𝟙 ((γ).characterObject nd χ) := by
  have sq : (χ (-1) : k) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp sq with h | h
  · obtain ⟨e⟩ := (γ).characterLift_unique nd χ isTensorInvertible_unit (by
      intro i
      have hv : (χ ((γ).degree i) : k) = 1 := by
        rcases Int.units_eq_one_or ((γ).degree i) with he | he
        · rw [he, map_one, Units.val_one]
        · rw [he, h]
      rw [hv, one_smul]
      exact Centralizes.unit_left _)
    rw [h]
    exact scalarTwist_iso r e (by rw [twist_tensorUnit, one_smul]; rfl)
  · obtain ⟨e⟩ := (γ).characterLift_unique nd χ (Y := f) ⟨f, hs, hs⟩ (by
      intro i
      rw [braiding k hs (((γ).component_simple_rep _ i).mpr rfl)]
      rcases Int.units_eq_one_or ((γ).degree i) with he | he <;> simp [he, h])
    rw [h]
    exact scalarTwist_iso r e ht

end monodromyParity
end CatLib
