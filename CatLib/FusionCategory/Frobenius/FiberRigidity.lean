/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:48:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Conormal
public import CatLib.FusionCategory.Frobenius.FullFiber
public import CatLib.FusionCategory.Frobenius.ConnectedQuotient

/-! # Rigidity of the finite fiber in Lemma 2.4

A connected algebra of trivial twist cannot have a proper Lagrangian
quotient. The conormal module vanishes by locality, so multiplication
on the kernel is epic. Lemma 2.2 then eliminates the kernel directly,
without having to choose a maximal nilpotent ideal.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits FiberIdeal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Transport
variable {C : Type*} [Category* C] [MonoidalCategory C] {A E : C} [MonObj A] [MonObj E]

/-- Pull the bimodule section back along a unital algebra isomorphism. -/
theorem separable_of_iso (q : A ⟶ E) [IsMonHom q] [IsIso q]
    (he : IsSeparableAlgebraObject E) : IsSeparableAlgebraObject A := by
  obtain ⟨s, ⟨hl, hr⟩, hs⟩ := he
  let u := q ≫ s ≫ inv (q ⊗ₘ q)
  have hu : u ≫ (q ⊗ₘ q) = q ≫ s := by simp [u]
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · apply (cancel_mono (q ⊗ₘ q)).mp
    rw [Category.assoc, hu, ← Category.assoc, IsMonHom.mul_hom, Category.assoc, hl,
      tensorHom_comp_whiskerLeft_assoc, Category.assoc, Category.assoc,
      whiskerRight_comp_tensorHom, IsMonHom.mul_hom,
      ← tensorHom_comp_whiskerRight, ← associator_inv_naturality_assoc,
      whiskerLeft_comp_tensorHom_assoc, hu]
  · apply (cancel_mono (q ⊗ₘ q)).mp
    rw [Category.assoc, hu, ← Category.assoc, IsMonHom.mul_hom, Category.assoc, hr,
      tensorHom_comp_whiskerRight_assoc, Category.assoc, Category.assoc,
      whiskerLeft_comp_tensorHom, IsMonHom.mul_hom,
      ← tensorHom_comp_whiskerLeft, ← associator_naturality_assoc,
      whiskerRight_comp_tensorHom_assoc, hu]
  · apply (cancel_mono q).mp
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, hu, Category.assoc, hs]
    simp
end Transport

section General
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (nd : IsMugerNondegenerate C) (t : BraidingTwist C)
    {A E : C} [MonObj A] [IsCommMonObj A] [MonObj E]
    (ht : t.θ.hom.app A = 𝟙 A) (hc : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)

include nd ht hc

/-- Any surjection from a connected algebra of trivial twist onto a
Lagrangian algebra is an isomorphism. -/
theorem iso_of_lagrangian_quotient (q : A ⟶ E) [IsMonHom q] [Epi q]
    (lag : IsLagrangianAlgebra ℂ E) : IsIso q := by
  have vanish : ∀ g : 𝟙_ C ⟶ kernel q, g = 0 := by
    have inj := injective_invariants ℂ E hc lag.1.2 q
    intro g
    apply (cancel_mono (kernel.ι q)).mp
    apply inj
    change (g ≫ kernel.ι q) ≫ q = (0 ≫ kernel.ι q) ≫ q
    simp
  have hz : IsZero (cokernel (product (k := ℂ) q)) :=
    isZero_of_quotient ℂ E nd lag t ht q (kernel.ι q) vanish (moduleObj q) (proj q)
  have := Preadditive.epi_of_isZero_cokernel _ hz
  have hj : IsZero (kernel q) := by
    by_contra nz
    obtain ⟨g, ng⟩ := invariant_of_epic_mul ℂ (product q) nz (product_assoc q) (product_comm q)
    exact ng (vanish g)
  have := Preadditive.mono_of_isZero_kernel q hj
  exact isIso_of_mono_of_epi q

/-- Once the proposed generators embed in every connected étale
quotient, the entire algebra is exhausted by these generators. -/
theorem iso_of_generators {Q : C} (f : Q ⟶ A)
    (hQ : fusionFPDim ℂ Q ^ 2 = fusionGlobalFPDim (C := C) ℂ)
    (hf : ∀ (B : Mon C) (q : A ⟶ B.X), Epi q → IsMonHom q →
      IsConnectedEtaleAlgebraObject ℂ B.X → Mono (f ≫ q)) :
    IsIso f ∧ IsLagrangianAlgebra ℂ A := by
  have hn : 𝟙 A ≠ 0 := by
    obtain ⟨x, nx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℂ (𝟙_ C ⟶ A) by rw [hc]; exact one_pos)
    intro h
    exact nx (by rw [← Category.comp_id x, h, comp_zero])
  obtain ⟨B, q, eq, mq, hb⟩ := exists_etale_quotient ℂ A hn
  let := hf B q eq mq hb
  obtain ⟨hi, hl⟩ := isIso_and_lagrangian ℂ B.X hb nd (f ≫ q) hQ
  let := iso_of_lagrangian_quotient nd t ht hc q hl
  have h : IsIso f := by
    rw [show f = (f ≫ q) ≫ inv q by simp]
    infer_instance
  exact ⟨h, ⟨⟨inferInstance, separable_of_iso q hb.1.2⟩, hc⟩, by
    rw [← fusionFPDim_iso ℂ (asIso f), hQ]⟩

omit nd ht [IsCommMonObj A] [BraidedCategory C] in
/-- A nonzero invariant with a specified first factor prevents the
corresponding generator from vanishing in any connected quotient. -/
theorem survives_of_product {X Y : C} (f : X ⟶ A) (g : Y ⟶ A)
    (v : 𝟙_ C ⟶ X ⊗ Y) (hv : v ≫ (f ⊗ₘ g) ≫ μ[A] ≠ 0)
    (q : A ⟶ E) [IsMonHom q] [Epi q] (he : Module.finrank ℂ (𝟙_ C ⟶ E) = 1) :
    f ≫ q ≠ 0 := by
  intro h
  apply hv
  apply injective_invariants ℂ E hc he q
  change (v ≫ (f ⊗ₘ g) ≫ μ[A]) ≫ q = 0 ≫ q
  rw [Category.assoc, Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, h]
  simp

end General

section Product
open DeligneTensorProduct
variable {M K : Type 1} [Category.{0} M] [Category.{0} K]
    [FusionCategory ℂ M] [FusionCategory ℂ K] [BraidedCategory K]
    [Fintype (SimpleClass M)] (T : DeligneTensorProduct.{0,1} ℂ M M K)
    [T.tensor.obj.Monoidal]

/-- The finite fiber conclusion of Lemma 2.4. For each color it
suffices to exhibit a nonzero invariant product containing that color. -/
theorem iso_of_full_support (nd : IsMugerNondegenerate K) (t : BraidingTwist K)
    {A : K} [MonObj A] [IsCommMonObj A]
    (ht : t.θ.hom.app A = 𝟙 A) (hc : Module.finrank ℂ (𝟙_ K ⟶ A) = 1)
    (f : (⨁ color ℂ T) ⟶ A)
    (hf : ∀ i, ∃ (Y : K) (g : Y ⟶ A) (v : 𝟙_ K ⟶ color ℂ T i ⊗ Y),
      v ≫ ((biproduct.ι (color ℂ T) i ≫ f) ⊗ₘ g) ≫ μ[A] ≠ 0) :
    IsIso f ∧ IsLagrangianAlgebra ℂ A := by
  apply iso_of_generators nd t ht hc f (colors_dimension ℂ T)
  intro B q eq mq he
  apply mono_of_colors ℂ T
  intro i
  obtain ⟨Y, g, v, hv⟩ := hf i
  rw [← Category.assoc]
  exact survives_of_product hc _ g v hv q he.2

end Product

end CatLib.Frobenius.FullFiber
