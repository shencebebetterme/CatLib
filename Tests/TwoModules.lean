/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:18:51 +08:00
-/
import CatLib.TwoCategory.Modules

/-! # Client tests for the module bicategory

The same 1-cells admit ordinary module-functor operations and bicategorical
operations, with the regular endomorphism category in diagrammatic order.
-/

open CategoryTheory CatLib CatLib.TwoCategory
noncomputable section
universe v u w t

section
open Bicategory
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [MultifusionCategory k C] {M N P : ModCat.{v,u} k C}

example (F : M ⟶ N) (G : N ⟶ P) :
    (F ≫ G).obj.toFunctor = F.obj.toFunctor ⋙ G.obj.toFunctor := rfl

example (F : M ⟶ N) {G H : N ⟶ P} (η : G ⟶ H) (m : M) :
    (F ◁ η).hom.hom.app m = η.hom.hom.app (F.obj.toFunctor.obj m) := rfl

example {F G : M ⟶ N} (η : F ⟶ G) (H : N ⟶ P) (r : k) :
    (r • η) ▷ H = r • (η ▷ H) := LocallyLinear.smul_whiskerRight r η H

example (F : M ⟶ N) (G : N ⟶ P) :
    (ModCat.forgetAction k C).map (F ≫ G) =
      (ModCat.forgetAction k C).map F ≫ (ModCat.forgetAction k C).map G := rfl

example (F G : M ⟶ N) : Module.Finite k (F ⟶ G) := inferInstance

example (F : M ⟶ N) : Σ G : N ⟶ M, Bicategory.Adjunction F G :=
  ModCat.rightAdjointData F

example (F : M ⟶ N) : Σ G : N ⟶ M, Bicategory.Adjunction G F :=
  ModCat.leftAdjointData F

example (a : Bicategory.Equivalence M N) : Nonempty (ModuleEquivalence C N M) :=
  ⟨(ModCat.toModuleEquivalence a).inverse⟩

example : FiniteAbelianCategory k (M ⟶ N) := inferInstance

variable [IsAlgClosed k] [CharZero k]

example (F : M ⟶ N) : IsFiniteSemisimple F :=
  LocallyFiniteSemisimple.semisimple (k := k) F

example (M : ModCat.{v,u} k C) : MultifusionCategory k (M ⟶ M) := endMultifusion k M

example (M : ModCat.{v,max t v} k C) :
    ∃ A : Mon C, ∃ h : IsSeparableAlgebraObject A.X,
      Nonempty (Bicategory.Equivalence M (ModCat.ofAlgebra k A h)) :=
  ModCat.exists_algebra_presentation k M

end

section
open MonoidalCategory
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MultifusionCategory k C]

example : (ModCat.regularEnd k C).functor.Monoidal := inferInstance
example : (ModCat.regularEnd k C).functor.Linear k := inferInstance

example (X Y m : C) :
    (((ModCat.regularEnd k C).functor.obj X ≫
      (ModCat.regularEnd k C).functor.obj Y).obj.toFunctor.obj m) = (m ⊗ X) ⊗ Y := rfl

example (M : ModCat.{v,u} k C) (F : ModCat.regular k C ⟶ M) :
    (ModCat.regularHom M).functor.obj F = F.obj.toFunctor.obj (𝟙_ C) := rfl

end

example (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FusionCategory k C] :
    SimpleObject (ModCat.regular k C) :=
  (ModCat.simple_regular_iff k C).mpr (FusionCategory.simpleUnit k)

example (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u)
    [Category.{v} C] [MultifusionCategory k C] (M : ModCat.{v,u} k C) :
    ∃ c : Condensation (ModCat.regular k C) M,
      Nonempty c.toCondensationMonad.Splitting := by
  obtain ⟨c⟩ := ModCat.regular_condenses k C M
  exact ⟨c, ⟨c.splitting⟩⟩

example (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u)
    [Category.{v} C] [MultifusionCategory k C] : Generates (ModCat.regular k C) :=
  ModCat.regular_generates k C

example (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u)
    [Category.{v} C] [FusionCategory k C] (M N : ModCat.{v,u} k C)
    [hM : SimpleObject M] [hN : SimpleObject N] : Linked M N :=
  ModCat.connected k C M N hM hN

#print axioms ModCat.bicategory
#print axioms ModCat.homOf
#print axioms ModCat.cell_ext
#print axioms ModCat.finite_cells
#print axioms ModCat.locallyLinear
#print axioms ModCat.forgetAction
#print axioms ModCat.adjunction
#print axioms ModCat.hasAdjoints
#print axioms ModCat.homFinite
#print axioms ModCat.regularHom
#print axioms ModCat.regularEnd
#print axioms ModCat.regularEnd_linear
#print axioms ModCat.regularEnd_monoidal
#print axioms ModCat.simple_regular_iff
#print axioms RightExactModuleFunctor.semisimple_of_multifusion
#print axioms ModCat.locallyFiniteSemisimple
#print axioms ModCat.equivalent_iff
#print axioms ModCat.ofAlgebra
#print axioms ModCat.exists_algebra_presentation
#print axioms epi_counit_of_separator
#print axioms ModCat.regular_condenses
#print axioms ModCat.regular_generates
#print axioms ModCat.connected
