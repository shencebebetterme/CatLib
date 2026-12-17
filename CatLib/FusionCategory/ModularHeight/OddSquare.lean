/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:23:27 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.TwistInvolution
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # A quadratic extension of the tensor unit

When the even part of a connected étale algebra is its unit, multiplication
identifies the tensor square of its nonzero odd part with the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {N : C} (w : N ⊗ N ⟶ 𝟙_ C)

/-- A split epimorphic pairing that associates on triples is invertible. -/
theorem isIso_pairing_of_assoc (c : 𝟙_ C ⟶ N ⊗ N) (wc : c ≫ w = 𝟙 _)
    (a : w ▷ N ≫ (λ_ N).hom = (α_ N N N).hom ≫ N ◁ w ≫ (ρ_ N).hom) : IsIso w := by
  have snake : (ρ_ N).inv ≫ N ◁ c ≫ (α_ N N N).inv ≫ w ▷ N ≫ (λ_ N).hom = 𝟙 N := by
    rw [a, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, wc, whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id]
  refine ⟨c, ?_, wc⟩
  calc
    _ = (ρ_ (N ⊗ N)).inv ≫ (N ⊗ N) ◁ c ≫ w ▷ (N ⊗ N) ≫ (λ_ (N ⊗ N)).hom := by
      rw [whisker_exchange_assoc w c]
      monoidal
    _ = (ρ_ (N ⊗ N)).inv ≫ (N ⊗ N) ◁ c ≫ (α_ (N ⊗ N) N N).inv ≫
          (w ▷ N ≫ (λ_ N).hom) ▷ N := by
      monoidal
    _ = N ◁ ((ρ_ N).inv ≫ N ◁ c ≫ (α_ N N N).inv ≫ w ▷ N ≫ (λ_ N).hom) := by
      conv => lhs; rw [a]
      monoidal
    _ = _ := by rw [snake, whiskerLeft_id]

end

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {M N : C} [MonObj M] (h : IsConnectedEtaleAlgebraObject ℂ M)
    (p : M ⟶ 𝟙_ C) (hp : η[M] ≫ p = 𝟙 _) (j : N ⟶ M) (q : M ⟶ N)
    (jp : j ≫ p = 0) (split : p ≫ η[M] + q ≫ j = 𝟙 M)

include h hp jp split in
private theorem odd_pairing_ne_zero (nj : j ≠ 0) : (j ⊗ₘ j) ≫ μ[M] ≫ p ≠ 0 := by
  intro z
  have z' : (j ⊗ₘ 𝟙 M) ≫ μ[M] ≫ p = 0 := by
    have e : (j ⊗ₘ η[M]) ≫ μ[M] ≫ p = 0 := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one_assoc,
        rightUnitor_naturality_assoc, jp, comp_zero]
    rw [← split, tensorHom_def', MonoidalPreadditive.whiskerLeft_add,
      Category.assoc, Preadditive.add_comp, whiskerLeft_comp, whiskerLeft_comp,
      Category.assoc, Category.assoc, ← tensorHom_def'_assoc, ← tensorHom_def'_assoc,
      z, e, comp_zero, comp_zero, add_zero]
  let := Frobenius.FiberPairing.perfect ℂ h p hp
  apply nj
  apply (cancel_mono (FrobeniusPairing.toDual p)).mp
  apply (cancel_mono (λ_ (Mᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  rw [comp_whiskerRight, Category.assoc, FrobeniusPairing.toDual_evaluation,
    ← tensorHom_id, z', zero_comp]
  simp

omit [BraidedCategory C] in
private theorem odd_pairing_assoc [Mono j] (w : N ⊗ N ⟶ 𝟙_ C)
    (hw : w ≫ η[M] = (j ⊗ₘ j) ≫ μ[M]) :
    w ▷ N ≫ (λ_ N).hom = (α_ N N N).hom ≫ N ◁ w ≫ (ρ_ N).hom := by
  apply (cancel_mono j).mp
  rw [Category.assoc, Category.assoc, Category.assoc,
    ← leftUnitor_naturality, ← rightUnitor_naturality, ← MonObj.one_mul,
    ← MonObj.mul_one, ← tensorHom_def'_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, hw,
    ← tensorHom_comp_whiskerRight_assoc, MonObj.mul_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

end

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {M : C} [MonObj M] (h : IsConnectedEtaleAlgebraObject ℂ M)
    (p : M ⟶ 𝟙_ C) (hp : η[M] ≫ p = 𝟙 _) (a : M ⟶ M)
    (ha : μ[M] ≫ a = (a ⊗ₘ a) ≫ μ[M]) (hne : a ≠ 𝟙 M)
    (avg : p ≫ η[M] = average a)
include h hp ha hne avg

/-- The odd summand has square one and trivial self-braiding. -/
theorem exists_odd :
    ∃ (N : C) (j : N ⟶ M), IsSplitMono j ∧ j ≫ a = -j ∧ Nonempty (M ≅ (𝟙_ C) ⊞ N) ∧
      Nonempty (N ⊗ N ≅ 𝟙_ C) ∧ (β_ N N).hom = 𝟙 _ := by
  have idem : (𝟙 M - p ≫ η[M]) ≫ (𝟙 M - p ≫ η[M]) = 𝟙 M - p ≫ η[M] := by
    simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% hp]
  obtain ⟨N,j,q,jq,qj⟩ := IsIdempotentComplete.idempotents_split M _ idem
  let : IsSplitMono j := IsSplitMono.mk' ⟨q,jq⟩
  have jp : j ≫ p = 0 := by
    rw [← Category.id_comp j, ← jq, Category.assoc j q j, qj, Category.assoc]
    simp [Preadditive.sub_comp, hp]
  have uq : η[M] ≫ q = 0 := by
    apply (cancel_mono j).mp
    rw [Category.assoc, qj, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hp, Category.id_comp, sub_self, zero_comp]
  have split : p ≫ η[M] + q ≫ j = 𝟙 M := by rw [qj, add_sub_cancel]
  have nj : j ≠ 0 := by
    intro z
    have eq : average a = 𝟙 M := by simpa [z, avg] using split
    have two := congrArg ((2 : ℂ) • ·) eq
    rw [average, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0), two_smul] at two
    exact hne (add_left_cancel two)
  have ja : j ≫ a = -j := by
    have eq : j ≫ average a = 0 := by rw [← avg, ← Category.assoc, jp, zero_comp]
    rw [average, Linear.comp_smul, Preadditive.comp_add, Category.comp_id,
      smul_eq_zero_iff_right (by norm_num : (2 : ℂ)⁻¹ ≠ 0), add_comm] at eq
    exact eq_neg_of_add_eq_zero_left eq
  let w := (j ⊗ₘ j) ≫ μ[M] ≫ p
  have hw : w ≫ η[M] = (j ⊗ₘ j) ≫ μ[M] := by
    unfold w
    rw [Category.assoc, Category.assoc, avg, ← Category.assoc]
    apply average_fixes
    rw [Category.assoc, ha, tensorHom_comp_tensorHom_assoc, ja, ← neg_one_smul ℂ j]
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
      neg_mul_neg, _root_.one_mul, one_smul]
  have nw : w ≠ 0 := odd_pairing_ne_zero h p hp j q jp split nj
  let := FusionCategory.simpleUnit (C := C) ℂ
  let := epi_of_nonzero_to_simple nw
  let := FusionCategory.projective ℂ (𝟙_ C)
  let : IsIso w := isIso_pairing_of_assoc w (Projective.factorThru (𝟙 _) w)
    (Projective.factorThru_comp ..) (odd_pairing_assoc j w hw)
  let e : M ≅ (𝟙_ C) ⊞ N := {
    hom := biprod.lift p q
    inv := biprod.desc η[M] j
    hom_inv_id := biprod.lift_desc.trans split
    inv_hom_id := by ext <;> simp [jp, uq, hp, jq] }
  refine ⟨N,j,inferInstance,ja,⟨e⟩,⟨asIso w⟩,?_⟩
  let := h.1.1
  apply (cancel_mono w).mp
  dsimp only [w]
  rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm_assoc, Category.id_comp]

end
end CatLib.ModularHeight
