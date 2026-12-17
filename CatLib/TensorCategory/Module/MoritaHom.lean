/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:56:44 +08:00
-/
module

public import CatLib.TensorCategory.Module.PrecompositionExact

/-! # The Hom functors of the Morita construction (EGNO 7.12.16)

The image of a module functor `F : N ⥤ P` is postcomposition with `F`.
Associativity of composition makes this a module functor for the
precomposition action of the reverse dual. A module transformation is
sent to left whiskering by each object of `Fun_C(M,N)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section Action
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (M : Type*) [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    {P : Type*} [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

/-- The interchange comparison is the associator of module functors. -/
def postLineator (F : RightExactModuleFunctor C N P k) (A : D) (H : X) :
    A ⊙ₗ (postcompose M F).obj H ≅ (postcompose M F).obj (A ⊙ₗ H) :=
  ObjectProperty.isoMk _ (ModuleFunctor.compAssoc A.unmop.unmop.obj H.obj F.obj).symm

/-- Postcomposition commutes with the action of the reverse dual by precomposition. -/
def equivariantPostcompose (F : RightExactModuleFunctor C N P k) : ModuleFunctor D X Y where
  toFunctor := postcompose M F
  linear := by
    let L := postcompose M F
    letI : L.LaxLeftLinear D := {
      μₗ A H := (postLineator M F A H).hom
      μₗ_naturality_left := by
        intro A B a H
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change F.obj.toFunctor.map (H.obj.toFunctor.map (a.unmop.unmop.hom.hom.app m)) ≫ 𝟙 _ =
          𝟙 _ ≫ F.obj.toFunctor.map (H.obj.toFunctor.map (a.unmop.unmop.hom.hom.app m))
        simp
      μₗ_naturality_right := by
        intro A H I f
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change F.obj.toFunctor.map (f.hom.hom.app _) ≫ 𝟙 _ =
          𝟙 _ ≫ F.obj.toFunctor.map (f.hom.hom.app _)
        simp
      μₗ_associativity := by
        intro A B H
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change 𝟙 _ ≫ F.obj.toFunctor.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp
      μₗ_unitality := by
        intro H
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change 𝟙 _ = 𝟙 _ ≫ F.obj.toFunctor.map (𝟙 _)
        simp }
    letI (A : D) (H : X) : IsIso (μₗ L A H) := (postLineator M F A H).isIso_hom
    exact ModuleInternalHom.leftLinearOfIsIso L

/-- The induced action on module transformations is ordinary whiskering. -/
def equivariantPostcomposeMap {F G : RightExactModuleFunctor C N P k} (a : F ⟶ G) :
    equivariantPostcompose M F ⟶ equivariantPostcompose M G where
  hom := (RightExactModuleFunctor.composition k C M N P).map a
  comm A H := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ a.hom.hom.app _ = a.hom.hom.app _ ≫ 𝟙 _
    simp

variable (k C N P) in
/-- The functor on Hom categories, forgetting exactness in the target. -/
def equivariantPostcomposition : RightExactModuleFunctor C N P k ⥤ ModuleFunctor D X Y where
  obj := equivariantPostcompose M
  map := equivariantPostcomposeMap M
  map_id F := ModuleFunctor.Hom.ext ((RightExactModuleFunctor.composition k C M N P).map_id F)
  map_comp a b := ModuleFunctor.Hom.ext ((RightExactModuleFunctor.composition k C M N P).map_comp a b)

end Action

universe u v w z t
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

/-- The functor on Hom categories in (7.36), with right exactness and
linearity supplied by the composition results of §7.11. -/
def moritaHom (exactN : IsExactModuleAction C N) (exactP : IsExactModuleAction C P) :
    letI := RightExactModuleFunctor.abelian k C M N
    letI := RightExactModuleFunctor.abelian k C M P
    RightExactModuleFunctor C N P k ⥤ RightExactModuleFunctor D X Y k := by
  letI := RightExactModuleFunctor.abelian k C M N
  letI := RightExactModuleFunctor.abelian k C M P
  exact (rightExactModuleFunctor D X Y k).lift (equivariantPostcomposition k C M N P) fun F =>
    ⟨(postcompose_exact M F exactN exactP).2, inferInstanceAs ((postcompose M F).Linear k)⟩

end CatLib.DualModuleCategory
