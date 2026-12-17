/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:08:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaComposition

/-! # Coherence of the Morita construction (EGNO 7.12.16)

The compositor is natural in both module functors. The two unit diagrams
and the associativity diagram hold for arbitrary composable functors,
allowing the source, intermediate and target categories to differ.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightExactModuleFunctor
open CategoryTheory MonoidalCategory

variable {k : Type*} [Field k] {C M N P T : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [Category* T] [Abelian T] [Linear k T] [MonoidalLeftAction C T]

/-- Associator for the composition of right-exact module functors. -/
def compAssoc (F : RightExactModuleFunctor C M N k) (G : RightExactModuleFunctor C N P k)
    (H : RightExactModuleFunctor C P T k) :
    (postcompose M H).obj ((postcompose M G).obj F) ≅
      (postcompose M ((postcompose N H).obj G)).obj F :=
  ObjectProperty.isoMk _ (ModuleFunctor.compAssoc F.obj G.obj H.obj)

/-- Left unitor, in diagrammatic composition order. -/
def idComp (F : RightExactModuleFunctor C M N k) :
    (postcompose M F).obj (𝟙_ (RightExactModuleFunctor C M M k)) ≅ F :=
  ObjectProperty.isoMk _ (ModuleFunctor.idComp F.obj)

/-- Right unitor, in diagrammatic composition order. -/
def compId (F : RightExactModuleFunctor C M N k) :
    (postcompose M (𝟙_ (RightExactModuleFunctor C N N k))).obj F ≅ F :=
  ObjectProperty.isoMk _ (ModuleFunctor.compId F.obj)

end CatLib.RightExactModuleFunctor

namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RightExactModuleFunctor.abelian

universe u v w z t s r
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]
    {T : Type s} [Category.{v} T] [Abelian T] [Linear k T] [MonoidalLeftAction C T]
    [LinearModuleCategory C T k] [FiniteAbelianCategory k T]
    {U : Type r} [Category.{v} U] [Abelian U] [Linear k U] [MonoidalLeftAction C U]
    [LinearModuleCategory C U k] [FiniteAbelianCategory k U]
    (exactN : IsExactModuleAction C N) (exactP : IsExactModuleAction C P)
    (exactT : IsExactModuleAction C T) (exactU : IsExactModuleAction C U)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k

local notation "Y" => RightExactModuleFunctor C M P k
local notation "Z" => RightExactModuleFunctor C M T k
local notation "W" => RightExactModuleFunctor C M U k
local notation "NP" => moritaHom k M exactN exactP
local notation "PT" => moritaHom k M exactP exactT
local notation "TU" => moritaHom k M exactT exactU
local notation "NT" => moritaHom k M exactN exactT
local notation "PU" => moritaHom k M exactP exactU
local notation "NU" => moritaHom k M exactN exactU
local notation "μ" => moritaHomCompIso k M

/-- Naturality of the compositor in the inner functor. -/
theorem moritaHomCompIso_natural_left {F F' : RightExactModuleFunctor C N P k}
    (f : F ⟶ F') (G : RightExactModuleFunctor C P T k) :
    (postcompose X ((PT).obj G)).map ((NP).map f) ≫ (μ exactN exactP exactT F' G).hom =
      (μ exactN exactP exactT F G).hom ≫ (NT).map ((postcompose N G).map f) := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext I
  apply ModuleFunctor.Hom.ext
  ext m
  change G.obj.toFunctor.map (f.hom.hom.app _) ≫ 𝟙 _ = 𝟙 _ ≫ G.obj.toFunctor.map (f.hom.hom.app _)
  simp

/-- Naturality of the compositor in the outer functor. -/
theorem moritaHomCompIso_natural_right (F : RightExactModuleFunctor C N P k)
    {G G' : RightExactModuleFunctor C P T k} (g : G ⟶ G') :
    (precompose Z ((NP).obj F)).map ((PT).map g) ≫ (μ exactN exactP exactT F G').hom =
      (μ exactN exactP exactT F G).hom ≫ (NT).map ((precompose T F).map g) := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext I
  apply ModuleFunctor.Hom.ext
  ext m
  change g.hom.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ g.hom.hom.app _
  simp

/-- The two ways to compare three successive postcompositions agree. -/
theorem moritaHom_associativity (F : RightExactModuleFunctor C N P k)
    (G : RightExactModuleFunctor C P T k) (H : RightExactModuleFunctor C T U k) :
    (postcompose X ((TU).obj H)).map (μ exactN exactP exactT F G).hom ≫
      (μ exactN exactT exactU ((postcompose N G).obj F) H).hom ≫
        (NU).map (compAssoc F G H).hom =
      (compAssoc ((NP).obj F) ((PT).obj G) ((TU).obj H)).hom ≫
        (precompose W ((NP).obj F)).map (μ exactP exactT exactU G H).hom ≫
          (μ exactN exactP exactU F ((postcompose P H).obj G)).hom := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext I
  apply ModuleFunctor.Hom.ext
  ext m
  change H.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp

/-- Coherence at the identity of the source module category. -/
theorem moritaHom_left_unitality (F : RightExactModuleFunctor C N P k) :
    (idComp ((NP).obj F)).hom =
      (postcompose X ((NP).obj F)).map (moritaHomUnitIso k M exactN).inv ≫
        (μ exactN exactN exactP (𝟙_ (RightExactModuleFunctor C N N k)) F).hom ≫
          (NP).map (idComp F).hom := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext I
  apply ModuleFunctor.Hom.ext
  ext m
  change 𝟙 _ = F.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
  simp

/-- Coherence at the identity of the target module category. -/
theorem moritaHom_right_unitality (F : RightExactModuleFunctor C N P k) :
    (compId ((NP).obj F)).hom =
      (precompose Y ((NP).obj F)).map (moritaHomUnitIso k M exactP).inv ≫
        (μ exactN exactP exactP F (𝟙_ (RightExactModuleFunctor C P P k))).hom ≫
          (NP).map (compId F).hom := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext I
  apply ModuleFunctor.Hom.ext
  ext m
  change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp

end CatLib.DualModuleCategory
