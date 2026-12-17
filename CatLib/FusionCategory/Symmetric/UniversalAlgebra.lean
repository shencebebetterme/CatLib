/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:13:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UniversalOperatorAlgebra
public import CatLib.FusionCategory.Symmetric.Separability

/-! # The connected étale algebra of a represented character quotient

For the universal family `u` on `A`, the unit is split by a linear form
`t : A ⟶ 𝟙`. If `f : X ⟶ A` belongs to the radical of `t(ab)`, all
contractions of `u(f)` with test families vanish. Universality gives `f = 0`,
so the form is perfect. In the positive symmetric case this yields a
connected étale algebra and hence a proper condensation whenever a nonunit
simple survives the character quotient.

See Deligne, *Catégories tensorielles*, and Etingof–Gelaki–Nikshych–Ostrik,
*Tensor Categories*, §9.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj OperatorFamily
set_option backward.isDefEq.respectTransparency false

/-- A split monic Frobenius transpose for a commutative algebra is an
isomorphism. Its mate splits in the other direction, and the Drinfeld
isomorphism identifies that mate with the original transpose. -/
theorem FrobeniusPairing.isIso_of_splitMono {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {A : C} [MonObj A] [IsCommMonObj A]
    (t : A ⟶ 𝟙_ C) [IsSplitMono (toDual t)] : IsIso (toDual t) := by
  let f := toDual t
  let g := retraction f
  have fg : f ≫ g = 𝟙 A := IsSplitMono.id _
  have h : (gᘁ ≫ (drinfeldIso A).inv) ≫ f = 𝟙 _ := by
    rw [show f = _ from (drinfeld_mate t).symm, Category.assoc, Iso.inv_hom_id_assoc]
    change gᘁ ≫ fᘁ = _
    rw [← comp_rightAdjointMate, fg, rightAdjointMate_id]
  let : Epi f := epi_of_epi_fac h
  change IsIso f
  exact ⟨⟨g, fg, by rw [← cancel_epi f, ← Category.assoc, fg, Category.id_comp, Category.comp_id]⟩⟩

namespace OperatorSystem.Character.IsUniversal

variable {C : Type*} [Category* C] {k : Type*} [Field k] [FusionCategory k C]
    [SymmetricCategory C] {W : ℕ → C} {S : OperatorSystem k W}
    {χ : S.Character} {A : C} {u : OperatorFamily W A} (h : χ.IsUniversal u)

/-- The unit of the representing algebra admits a retraction `t : A ⟶ 𝟙`. -/
theorem exists_form : ∃ t : A ⟶ 𝟙_ C, h.one ≫ t = 𝟙 _ := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := FusionCategory.projective k (𝟙_ C)
  let := injective_of_projective (𝟙_ C)
  let := mono_of_nonzero_from_simple h.one_ne_zero
  exact ⟨Injective.factorThru (𝟙 _) h.one, Injective.comp_factorThru ..⟩

/-- The form evaluates a scalar point at its character value. -/
theorem scalar_form (t : A ⟶ 𝟙_ C) (ht : h.one ≫ t = 𝟙 _) (f : 𝟙_ C ⟶ A) :
    f ≫ t = χ.eval (u.pre f) • 𝟙 _ := by
  rw [← ht, ← Linear.smul_comp, h.scalar_one]

/-- The left radical of `t(ab)` is zero because all tests in the defining
character quotient are represented by morphisms into `A`. -/
theorem mono_toDual (t : A ⟶ 𝟙_ C) (ht : h.one ≫ t = 𝟙 _) :
    letI := h.algebra
    Mono (FrobeniusPairing.toDual t) := by
  let := h.algebra
  apply Preadditive.mono_of_cancel_zero
  intro X f hf
  apply h.inj
  rw [pre_zero]
  intro Y c hc p
  obtain ⟨g,hg⟩ := h.surj c hc
  have eq := ((h.product_spec (f := f) (.refl _) hg hc).pre p).eval_eq
  rw [pre_comp] at eq
  rw [eq, zero_product, zero_pre, map_zero]
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  apply smul_left_injective k (id_nonzero (𝟙_ C))
  dsimp only
  rw [← h.scalar_form t ht, zero_smul]
  change (p ≫ (f ⊗ₘ g) ≫ μ[A]) ≫ t = 0
  rw [Category.assoc, Category.assoc, ← FrobeniusPairing.toDual_evaluation,
    tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, hf,
    MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, comp_zero]

/-- The represented character quotient carries a perfect Frobenius pairing
`A ⊗ A ⟶ A ⟶ 𝟙` for every normalized form `t`. -/
theorem perfect_pairing (t : A ⟶ 𝟙_ C) (ht : h.one ≫ t = 𝟙 _) :
    letI := h.algebra
    IsIso (FrobeniusPairing.toDual t) := by
  let := h.algebra
  let := h.commutative
  let := h.mono_toDual t ht
  let := FusionCategory.projective k A
  let := injective_of_projective A
  let f := FrobeniusPairing.toDual t
  let : IsSplitMono f := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) f,
    Injective.comp_factorThru ..⟩
  exact FrobeniusPairing.isIso_of_splitMono t

end OperatorSystem.Character.IsUniversal

namespace OperatorSystem.Character.IsUniversal
section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem k W} {χ : S.Character} {A : C}
    {u : OperatorFamily W A} (h : χ.IsUniversal u) (pos : IsPositiveSymmetricOver k C)

/-- In a positive symmetric category the representing algebra is connected étale. -/
theorem connected_etale_over (pos : IsPositiveSymmetricOver k C) :
    letI := h.algebra
    IsConnectedEtaleAlgebraObject k A := by
  let := h.algebra
  let := h.commutative
  obtain ⟨t,ht⟩ := h.exists_form
  let := h.perfect_pairing t ht
  exact ⟨⟨h.commutative, pos.separable_of_pairing A h.connected t⟩, h.connected⟩

include h pos in
/-- A nonzero character class on a nonunit simple yields a proper connected
étale algebra in the ambient symmetric category. -/
theorem not_anisotropic_over (i : SimpleClass C) (hi : i ≠ fusionUnitClass k)
    (a : OperatorFamily W i.rep) (ha : a ∈ S.space i.rep) (hne : ¬ χ.Equivalent a 0) :
    ¬ IsCompletelyAnisotropic k C := by
  let := h.algebra
  apply (h.connected_etale_over pos).not_anisotropic i hi (h.classify a ha)
  intro z
  have eq := h.classify_spec a ha
  rw [z, pre_zero] at eq
  exact hne eq

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem ℂ W} {χ : S.Character} {A : C}
    {u : OperatorFamily W A} (h : χ.IsUniversal u) (pos : IsPositiveSymmetric C)

theorem connected_etale (pos : IsPositiveSymmetric C) :
    letI := h.algebra
    IsConnectedEtaleAlgebraObject ℂ A :=
  h.connected_etale_over pos.toOver

include h pos in
theorem not_anisotropic (i : SimpleClass C) (hi : i ≠ fusionUnitClass ℂ)
    (a : OperatorFamily W i.rep) (ha : a ∈ S.space i.rep) (hne : ¬ χ.Equivalent a 0) :
    ¬ IsCompletelyAnisotropic ℂ C :=
  h.not_anisotropic_over pos.toOver i hi a ha hne

end OperatorSystem.Character.IsUniversal
end CatLib
