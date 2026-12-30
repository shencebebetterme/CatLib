/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:30:36 +08:00
-/
module

import CatLib.FusionCategory.Unitarity.DualModel
import CatLib.FusionCategory.Unitarity.ModuleNorm

/-! # Unitary presentations, functor categories and duals

The three Hom universes are independent. The examples do not choose a
dagger, an algebra object or an indecomposable component of either input.
-/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib CatLib.TensorCategory
open CatLib.Unitary.Modules

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

universe a b c u v w

section Modules
variable {C : Type u} {M : Type v} {N : Type w} [Category.{a} C] [Category.{b} M]
  [Category.{c} N] [UFC C] [Abelian M] [Abelian N] [Linear ℂ M] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N]

example (ss : ∀ m : M, IsFiniteSemisimple m) :
    GradedHilbert.UnitaryModel (DualModuleCategory C M ℂ) :=
  dualModelOfFinite C ss

example (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
    (F : ModuleFunctor C M N) :
    ∃ (P : Presentation.{max u a} C M) (Q : Presentation.{max u a} C N)
      (G : (unitaryFunctor C P.model Q.model).FullSubcategory),
        Nonempty ((P.functors Q).functor.obj G ≅ F) := by
  obtain ⟨P⟩ := Presentation.nonempty C sM
  obtain ⟨Q⟩ := Presentation.nonempty C sN
  exact ⟨P,Q,(P.functors Q).inverse.obj F,⟨(P.functors Q).counitIso.app F⟩⟩

variable (P : Presentation.{max u a} C M) (Q : Presentation.{max u a} C N)

example : (P.functors Q).functor.Linear ℂ := inferInstance
example : (P.functors P).functor.Monoidal := inferInstance

example (F G : (unitaryFunctor C P.model Q.model).FullSubcategory) :
    Nonempty ((P.functors Q).functor.obj F ≅ (P.functors Q).functor.obj G) ↔
      ∃ i : F ≅ G, IsUnitaryIso i :=
  P.isomorphic_iff Q F G

end Modules

section Multifusion
variable (C : Type u) [Category.{a} C] [MultifusionCategory ℂ C]
  [CStarCategory C] [UnitaryMonoidalCategory C]

example : Nonempty (GradedHilbert.UnitaryModel C) := ⟨.ofUnitary C⟩
end Multifusion

#print axioms CatLib.Semisimple.exists_hilbert_model
#print axioms CatLib.Semisimple.nonempty_cstar
#print axioms GradedHilbert.UnitaryModel.nonempty_multifusion_iff
#print axioms Presentation.nonempty_iff
#print axioms Presentation.change
#print axioms Presentation.lift_equivalence
#print axioms Presentation.comparison_phase
#print axioms rightExactEquivalence
#print axioms evaluationCStar_eq
#print axioms norm_isGreatest
#print axioms norm_le_iff_simple
#print axioms dualEquivalence
#print axioms multifusionDual
#print axioms unitaryDual
#print axioms dualModelOfFinite
#print axioms dualModel
