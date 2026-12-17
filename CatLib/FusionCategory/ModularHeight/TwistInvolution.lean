/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:19:54 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Row
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # The ribbon twist and averaging on connected étale algebras

The transpose of multiplication intertwines the twist with its mate.
Invariance of the fiber pairing then makes the twist an involution.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits FrobeniusPairing FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

include h

/-- The twist is an involution on every connected étale algebra. -/
theorem IsConnectedEtaleAlgebraObject.twist_square (r : RibbonStructure C) :
    r.θ.hom.app A ≫ r.θ.hom.app A = 𝟙 A := by
  obtain ⟨t,ht⟩ := Frobenius.FiberPairing.exists_retraction k h
  let := h.1.1
  let := Frobenius.FiberPairing.perfect k h t ht
  let a : A ⟶ A := r.θ.hom.app A
  have at' : a ≫ t = t := by
    have e : t ≫ r.θ.hom.app (𝟙_ C) = a ≫ t := r.θ.hom.naturality _
    rw [show r.θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) from twist_tensorUnit _, Category.comp_id] at e
    exact e.symm
  have nat : a ≫ toDual t = toDual t ≫ aᘁ := by
    rw [show rightAdjointMate a = r.θ.hom.app (Aᘁ : C) from r.ribbon A]
    exact (r.θ.hom.naturality _).symm
  have inv : (a ⊗ₘ a) ≫ μ[A] ≫ t = μ[A] ≫ t := by
    rw [← Category.assoc, ← show μ[A] ≫ a = _ from r.toBraidingTwist.mul_hom A,
      Category.assoc, at']
  change a ≫ a = 𝟙 A
  apply (cancel_mono (toDual t)).mp
  apply (cancel_mono (λ_ (Aᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  rw [Category.assoc, nat, Category.id_comp, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, toDual_evaluation, ← tensorHom_def_assoc, inv]

/-- Inserting a nontrivial multiplicative endomorphism into one leg of a
separability section makes the composite with multiplication vanish. -/
theorem IsConnectedEtaleAlgebraObject.twistedProduct_zero
    {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s)
    (a : A ⟶ A) (ha : μ[A] ≫ a = (a ⊗ₘ a) ≫ μ[A]) (hne : a ≠ 𝟙 A) :
    s ≫ a ▷ A ≫ μ[A] = 0 := by
  let := h.1.1
  let := RightModules.simple_regular_of_finrank_one k A
    (RightModules.semisimple_of_fusion k h.1.2 _) h.2
  let u : RightModules.regular A ⟶ RightModules.regular A :=
    ⟨twistedProduct (A := A) s a, (twistedProduct_right hs a).symm⟩
  by_contra n
  have nu : u ≠ 0 := fun z => n (congrArg Monad.Algebra.Hom.f z)
  let : IsIso u := isIso_of_hom_simple nu
  let : IsIso (twistedProduct s a) := (rightModuleMonad A).forget.map_isIso u
  exact hne (eq_id_of_isIso_twistedProduct hs a ha)

end

namespace ModularHeight
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A X : C}

/-- Project onto the fixed space of an involution. -/
def average (a : A ⟶ A) := (2 : ℂ)⁻¹ • (𝟙 A + a)

theorem average_fixes {a : A ⟶ A} {i : X ⟶ A} (e : i ≫ a = i) : i ≫ average a = i := by
  rw [average, Linear.comp_smul, Preadditive.comp_add, Category.comp_id, e,
    ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem average_comp {a : A ⟶ A} (e : a ≫ a = 𝟙 A) : average a ≫ a = average a := by
  rw [average, Linear.smul_comp, Preadditive.add_comp, Category.id_comp, e, add_comm]

theorem split_average {a : A ⟶ A} (e : a ≫ a = 𝟙 A) :
    ∃ (B : C) (i : B ⟶ A) (q : A ⟶ B), i ≫ q = 𝟙 B ∧ q ≫ i = average a ∧ i ≫ a = i := by
  obtain ⟨B,i,q,hi,hq⟩ := IsIdempotentComplete.idempotents_split A _
    (average_fixes (average_comp e))
  refine ⟨B,i,q,hi,hq,?_⟩
  have h : i ≫ average a = i := by rw [← hq, ← Category.assoc, hi, Category.id_comp]
  rw [← h, Category.assoc, average_comp e]

end ModularHeight
end CatLib
