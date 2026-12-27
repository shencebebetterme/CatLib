/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:34:21 +08:00
-/
import CatLib.TensorCategory.Bimodule.TorusInvariant

/-! # FRS crossing convention, normalizations, and vacuum -/
open CategoryTheory MonoidalCategory MonObj CatLib CatLib.TensorCategory
attribute [local instance] _root_.Bimod.bimodPreadditive _root_.Bimod.bimodLinear

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A]

example (U V : C) :
    (Bimod.induce (Bimod.regular (Mon.mk A)) true false U V).actLeft =
        (α_ A (U ⊗ A) V).inv ≫ ((α_ A U A).inv ≫ (β_ A U).hom ▷ A ≫ (α_ U A A).hom ≫
          U ◁ μ[A]) ▷ V ∧
    (Bimod.induce (Bimod.regular (Mon.mk A)) true false U V).actRight =
        (α_ (U ⊗ A) V A).hom ≫ (U ⊗ A) ◁ (β_ V A).hom ≫ (α_ (U ⊗ A) A V).inv ≫
          ((α_ U A A).hom ≫ U ◁ μ[A]) ▷ V :=
  ⟨rfl, rfl⟩

variable {k : Type*} [Field k] [IsAlgClosed k] [RightRigidCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [ComonObj A]
  {θ : 𝟭 C ≅ 𝟭 C} (h : IsSpecialSymmetricFrobenius k θ A) (hm : IsModular k θ)
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
include h hm

example (D z : k) : Commute (D⁻¹ • sMatrix k θ) (torusMatrix k A) ∧
    Commute (z • twistMatrix k θ) (torusMatrix k A) := h.commute hm _ _

example (i : SimpleClass C) (ei : i.rep ≅ 𝟙_ C) :
    Bimod.inductionMultiplicity k true false (Mon.mk A) i.rep i.rep =
      Module.finrank k (Bimod.regular (Mon.mk A) ⟶ Bimod.regular (Mon.mk A)) ∧
      (Bimod.inductionMultiplicity k true false (Mon.mk A) i.rep i.rep = 1 ↔
        Simple (Bimod.regular (Mon.mk A))) := by
  have := hm.1.1
  exact h.vacuum ei

example [CharZero k] (i : SimpleClass C) (ei : i.rep ≅ 𝟙_ C) :
    IsModularInvariant i (sMatrix k θ) (fun j : SimpleClass C => twistScalar k θ j.rep)
      (torusMatrix k A) ↔ Simple (Bimod.regular (Mon.mk A)) :=
  h.isModularInvariant_iff hm i ei

#print axioms IsSpecialSymmetricFrobenius.commute
#print axioms IsSpecialSymmetricFrobenius.vacuum
#print axioms IsSpecialSymmetricFrobenius.isModularInvariant_iff
#print axioms CatLib.TensorCategory.Bimod.simple_iff_carrier
