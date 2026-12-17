/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:14:25 +08:00
-/
import CatLib.FusionCategory.Symmetric.UniversalAlgebra

/-! # Client tests for the algebra represented by a universal operator family -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.OperatorSystem.Character

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem ℂ W} {χ : S.Character} {A : C}
    {u : OperatorFamily W A} (h : χ.IsUniversal u)

example : letI := h.algebra
          IsCommMonObj A := h.commutative

example (t : A ⟶ 𝟙_ C) (ht : h.one ≫ t = 𝟙 _) :
    letI := h.algebra
    IsIso (FrobeniusPairing.toDual t) := h.perfect_pairing t ht

example (pos : IsPositiveSymmetric C) :
    letI := h.algebra
    IsConnectedEtaleAlgebraObject ℂ A := h.connected_etale pos

include h in
example (pos : IsPositiveSymmetric C) (i : SimpleClass C) (hi : i ≠ fusionUnitClass ℂ)
    (a : OperatorFamily W i.rep) (ha : a ∈ S.space i.rep) (hne : ¬ χ.Equivalent a 0) :
    ¬ IsCompletelyAnisotropic ℂ C := h.not_anisotropic pos i hi a ha hne

#print axioms equivalent_scalar
#print axioms IsUniversal.algebra
#print axioms IsUniversal.commutative
#print axioms IsUniversal.connected
#print axioms FrobeniusPairing.isIso_of_splitMono
#print axioms IsUniversal.mono_toDual
#print axioms IsUniversal.perfect_pairing
#print axioms IsUniversal.connected_etale
#print axioms IsUniversal.not_anisotropic
