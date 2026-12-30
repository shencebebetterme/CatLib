/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:30:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DegreeProjector
public import Mathlib.CategoryTheory.Monoidal.Bimod

/-! # Homogeneous projections of bimodule objects

When the two acting algebras lie in the neutral component, projecting
the underlying object onto any degree respects both module actions.
Consequently the carrier of a simple bimodule has a unique degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading

open CategoryTheory Limits MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem _root_.CategoryTheory.Bimod.forget_faithful {E : Type*} [Category* E] [MonoidalCategory E]
    (A B : Mon E) : (Bimod.forget A (B := B)).Faithful :=
  ⟨fun {_X _Y f g} h => Bimod.hom_ext f g h⟩

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
    (γ : FusionGrading k C G)

variable {A B : Mon C} (hA : γ.component k C 1 A.X) (hB : γ.component k C 1 B.X)

/-- Projection onto a single carrier degree is natural in bimodules over
any two neutral associative algebras. -/
def bimodDegreeProjector (g : G) : 𝟭 (Bimod A B) ⟶ 𝟭 (Bimod A B) where
  app M := {
    hom := (γ.degreeProjector g).app M.X
    left_act_hom := by
      have pres (i : SimpleClass C) : γ.component k C (γ.degree i) (A.X ⊗ i.rep) := by
        simpa using γ.tensor_support hA ((γ.component_simple_rep _ i).mpr rfl)
      exact ((γ.degreeProjector g).naturality M.actLeft).trans
        (congrArg (· ≫ M.actLeft) (γ.degreeProjector_map (tensorLeft A.X) pres g M.X))
    right_act_hom := by
      have pres (i : SimpleClass C) : γ.component k C (γ.degree i) (i.rep ⊗ B.X) := by
        simpa using γ.tensor_support ((γ.component_simple_rep _ i).mpr rfl) hB
      exact ((γ.degreeProjector g).naturality M.actRight).trans
        (congrArg (· ≫ M.actRight) (γ.degreeProjector_map (tensorRight B.X) pres g M.X)) }
  naturality _ _ f := Bimod.hom_ext _ _ ((γ.degreeProjector g).naturality f.hom)

@[simp] theorem bimodDegreeProjector_hom (g : G) (M : Bimod A B) :
    ((γ.bimodDegreeProjector hA hB g).app M).hom = (γ.degreeProjector g).app M.X := rfl

theorem bimodDegreeProjector_idempotent (g : G) :
    γ.bimodDegreeProjector hA hB g ≫ γ.bimodDegreeProjector hA hB g =
      γ.bimodDegreeProjector hA hB g := by
  ext M : 2
  apply Bimod.hom_ext
  exact NatTrans.congr_app (simpleSupportProjector_idempotent (k := k) (fun i => γ.degree i = g)) M.X


omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The categorical zero morphism has zero underlying arrow for any choice of
zero morphisms on the bimodule category. -/
theorem bimod_zero_hom [HasZeroMorphisms (Bimod A B)] (M N : Bimod A B) :
    (0 : M ⟶ N).hom = 0 := by
  let z : N ⟶ N := ⟨0, by simp, by simp⟩
  have eq := congrArg Bimod.Hom.hom (show (0 : M ⟶ N) ≫ z = 0 from zero_comp)
  change (0 : M ⟶ N).hom ≫ (0 : N.X ⟶ N.X) = (0 : M ⟶ N).hom at eq
  simpa using eq.symm

include hA hB in
/-- A homogeneous projector preserves both actions by neutral algebras. -/
theorem bimod_liftsDegrees :
    γ.LiftsDegrees (Bimod.forget A (B := B)) :=
  fun g M => ⟨(γ.bimodDegreeProjector hA hB g).app M,rfl⟩

include hA hB in
/-- A simple bimodule over neutral algebras has a unique homogeneous carrier
degree. No separability or commutativity of the algebras is required. -/
theorem existsUnique_component_of_simple_bimod [Preadditive (Bimod A B)] [HasKernels (Bimod A B)]
    (M : Bimod A B) [Simple M] : ∃! g : G, γ.component k C g M.X := by
  let U := Bimod.forget A (B := B)
  let : U.Faithful := Bimod.forget_faithful A B
  let : U.PreservesZeroMorphisms := ⟨fun X Y => bimod_zero_hom X Y⟩
  exact (γ.bimod_liftsDegrees hA hB).homogeneous M

end CatLib.FusionGrading
