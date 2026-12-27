/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:48:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CharacterRealization
public import CatLib.Modular.PositiveTwist

/-! # The neutral component and twists of lifted characters

If the twist of a lifted character is its value on a fixed element, the
balancing axiom forces all the lifts to centralize each other. Separation by
characters then puts these invertibles in the neutral component. Taking the
identity element recovers the case of trivial twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [CommGroup G]
  (γ : FusionGrading k C G) (nd : IsMugerNondegenerate C)

/-- A representative of the invertible realizing a grading character. -/
abbrev characterObject (χ : G →* kˣ) := (fromSkeleton C).obj (γ.characterLift nd χ).val

theorem characterObject_invertible (χ : G →* kˣ) :
    IsTensorInvertible (γ.characterObject nd χ) :=
  invertibleRepresentative _

theorem characterObject_tensor (χ ψ : G →* kˣ) :
    Nonempty (γ.characterObject nd χ ⊗ γ.characterObject nd ψ ≅ γ.characterObject nd (χ * ψ)) := by
  apply toSkeleton_eq_toSkeleton_iff.mp
  simp only [characterObject, Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, map_mul,
    Units.val_mul]

variable (r : RibbonStructure C) {c : G}
  (ht : ∀ χ : G →* kˣ, r.θ.hom.app (γ.characterObject nd χ) =
    (χ c : k) • 𝟙 (γ.characterObject nd χ))

include ht in
/-- The character formula for the twist forces pairwise centralization. -/
theorem characterObject_centralizes (χ ψ : G →* kˣ) :
    Centralizes (γ.characterObject nd χ) (γ.characterObject nd ψ) := by
  obtain ⟨e⟩ := γ.characterObject_tensor nd χ ψ
  have htensor := scalarTwist_iso r e (ht (χ * ψ))
  rw [r.tensor, ht χ, ht ψ, MonoidHom.mul_apply, Units.val_mul] at htensor
  apply (smul_right_injective _ (mul_ne_zero (χ c).ne_zero (ψ c).ne_zero))
  simpa only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    whiskerLeft_id, id_whiskerRight, Category.comp_id, smul_smul, mul_comm] using htensor

include ht in
/-- Under the twist condition, tensoring with lifts preserves the original grading. -/
theorem characterObject_neutral [Finite G] (ψ : G →* kˣ) :
    γ.component k C 1 (γ.characterObject nd ψ) := by
  let := FusionCategory.simpleUnit (C := C) k
  let := (γ.characterObject_invertible nd ψ).simple
  let g := γ.degree (SimpleClass.of (γ.characterObject nd ψ))
  have hg : γ.component k C g (γ.characterObject nd ψ) :=
    (γ.component k C g).prop_of_iso (SimpleClass.repOfIso _)
      ((γ.component_simple_rep g _).mpr rfl)
  have hg1 : g = 1 := by
    apply (CommGroup.forall_apply_eq_apply_iff G (M := k)).mp
    intro χ
    rw [map_one]
    apply Units.ext
    let := ((γ.characterObject_invertible nd χ).tensor (γ.characterObject_invertible nd ψ)).simple
    have hβ := γ.characterLift_braiding nd χ hg
    have hc := γ.characterObject_centralizes nd r ht χ ψ
    apply smul_left_injective k (id_nonzero (γ.characterObject nd χ ⊗ γ.characterObject nd ψ))
    simp only [Units.val_one, one_smul]
    exact hβ.symm.trans hc
  exact hg1 ▸ hg

end CatLib.FusionGrading
