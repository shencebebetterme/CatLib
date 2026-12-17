/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:34:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Lemma24

/-! # Full support for a family of distinct simple colors

Only the dimension, twist and simple summands of the generator are
used in the closed-fiber argument. Stating it this way also makes
the two local conclusions available in a small braided model.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits MonObj BraidCoinvariants ColoredBraid RingExtension
open scoped ScalarExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type*} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)

structure FullColors : Prop where
  simple : ∀ i, Simple (F i)
  separate : ∀ i j, i ≠ j → ∀ f : F i ⟶ F j, f = 0
  dimension : fusionFPDim ℂ Q ^ 2 = fusionGlobalFPDim (C := C) ℂ

omit [BraidedCategory C] [Fintype I] in
theorem FullColors.mono (h : FullColors F) {E : C} (f : Q ⟶ E)
    (hf : ∀ i, biproduct.ι F i ≫ f ≠ 0) : Mono f := by
  let (i : I) : Simple (F i) := h.simple i
  let (i : I) : Projective (F i) := FusionCategory.projective ℂ _
  let (i : I) : Injective (F i) := injective_of_projective _
  let (i : I) : Mono (biproduct.ι F i ≫ f) := mono_of_nonzero_from_simple (hf i)
  let p (i : I) := Injective.factorThru (𝟙 _) (biproduct.ι F i ≫ f)
  suffices f ≫ biproduct.lift p = 𝟙 _ from mono_of_mono_fac this
  apply biproduct.hom_ext'
  intro i
  apply biproduct.hom_ext
  intro j
  rw [Category.comp_id, Category.assoc, Category.assoc, biproduct.lift_π, ← Category.assoc]
  by_cases e : i = j
  · subst j
    rw [biproduct.ι_π_self]
    exact Injective.comp_factorThru ..
  · rw [biproduct.ι_π_ne _ e]
    exact h.separate i j e _

attribute [local instance] Abelian.hasFiniteBiproducts

variable (nd : IsMugerNondegenerate C) (t : BraidingTwist C)
    (ht : t.θ.hom.app (⨁ F) = 𝟙 (⨁ F)) (hc : FullColors F)
include nd ht hc

theorem simple_lagrangian (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal F ≤ m) (D : FiberModel Q m) :
    IsIso D.generator ∧ IsLagrangianAlgebra ℂ D.A := by
  apply iso_of_generators nd t (D.twist t ht) D.connected D.generator hc.dimension
  intro E q eq mq he
  apply FullColors.mono F hc
  have hmul (i j : ℕ) : BraidCoinvariants.mul Q i j ≫ D.incl (i+j) ≫ q =
      ((D.incl i ≫ q) ⊗ₘ (D.incl j ≫ q)) ≫ μ[E.X] := by
    rw [← Category.assoc, D.incl_mul, Category.assoc]
    change _ ≫ μ[D.A] ≫ q = _
    rw [IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
  intro i
  rw [FiberModel.generator, Category.assoc]
  refine survives F (fun n => D.incl n ≫ q) hmul m ha ?_ i
  intro n v h
  apply (D.invariant_zero n v).mp
  apply injective_invariants ℂ E.X D.connected he.2 q
  change (v ≫ D.incl n) ≫ q = 0 ≫ q
  rw [Category.assoc, h, zero_comp]

theorem simple_lemma24 (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal] (ha : ¬ fullIdeal F ≤ m) :
    ∃ h : BaseColumns.GeneratedFreely Q (Localization.AtPrime m),
      letI := BaseColumns.monObj Q (Localization.AtPrime m) h
      IsSeparableAlgebraObject (ofObj ℂ (Localization.AtPrime m) Q) := by
  let D := fiberModel Q m
  obtain ⟨hi,hl⟩ := simple_lagrangian F nd t ht hc m ha D
  have hf : BaseColumns.GeneratedFreely Q (Localization.AtPrime m) :=
    BaseColumns.generatedFreely_of_localization Q m.primeCompl
      (localized_bijective_of_simples Q m.primeCompl
        (fun Y _ => D.localized_of_lagrangian hi hl Y))
  exact ⟨hf, BaseColumns.separable_atPoint Q m hf D hi hl.1⟩

end CatLib.Frobenius.FullFiber
