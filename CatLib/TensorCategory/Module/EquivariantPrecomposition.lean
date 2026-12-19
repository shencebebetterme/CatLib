/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:54:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.PrecompositionAction
public import CatLib.TensorCategory.Module.RestrictionMonoidal

/-! # Coherent precomposition commuting with postcomposition -/

@[expose] public section
noncomputable section
namespace CatLib.MixedRankOne
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (A M W : Type*) [Category* A] [MonoidalCategory A]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction A M]
    [Category* W] [Abelian W] [Linear k W] [MonoidalLeftAction A W]

local notation "R" => RightExactModuleFunctor A M W k
local notation "D" => DualModuleCategory A W k
local notation "Q" => DualModuleCategory A M k
open Functor.LaxLeftLinear

def preLineator (X : Q) (Y : D) (H : R) :
    Y ⊙ₗ (precompose W X.unmop).obj H ≅ (precompose W X.unmop).obj (Y ⊙ₗ H) :=
  ObjectProperty.isoMk _ (ModuleFunctor.compAssoc X.unmop.obj H.obj Y.unmop.obj)

def pre (X : Q) : ModuleFunctor D R R where
  toFunctor := precompose W X.unmop
  linear := by
    let L := precompose W X.unmop
    letI : L.LaxLeftLinear D := {
      μₗ Y H := (preLineator k A M W X Y H).hom
      μₗ_naturality_left := by
        intro Y Z f H
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change f.unmop.hom.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.unmop.hom.hom.app _
        simp
      μₗ_naturality_right := by
        intro Y H I f
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change Y.unmop.obj.toFunctor.map (f.hom.hom.app _) ≫ 𝟙 _ =
          𝟙 _ ≫ Y.unmop.obj.toFunctor.map (f.hom.hom.app _)
        simp
      μₗ_associativity := by
        intro Y Z H
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ Y.unmop.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _
        simp
      μₗ_unitality := by
        intro H
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        simp }
    letI (Y : D) (H : R) : IsIso (μₗ L Y H) := (preLineator k A M W X Y H).isIso_hom
    exact ModuleInternalHom.leftLinearOfIsIso L

def preMap {X Z : Q} (f : X ⟶ Z) : pre k A M W X ⟶ pre k A M W Z where
  hom := (RightExactModuleFunctor.composition k A M M W).flip.map f.unmop
  comm Y H := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ Y.unmop.obj.toFunctor.map (H.obj.toFunctor.map (f.unmop.hom.hom.app m)) =
      Y.unmop.obj.toFunctor.map (H.obj.toFunctor.map (f.unmop.hom.hom.app m)) ≫ 𝟙 _
    simp

def translations : Q ⥤ ModuleFunctor D R R where
  obj := pre k A M W
  map := preMap k A M W
  map_id X := ModuleFunctor.Hom.ext
    ((RightExactModuleFunctor.composition k A M M W).flip.map_id X.unmop)
  map_comp a b := ModuleFunctor.Hom.ext
    ((RightExactModuleFunctor.composition k A M M W).flip.map_comp a.unmop b.unmop)

local notation "T" => translations k A M W

def translationUnit : 𝟙_ (ModuleFunctor D R R) ≅ (T).obj (𝟙_ Q) := by
  let u : (𝟙_ (ModuleFunctor D R R)).toFunctor ≅ ((T).obj (𝟙_ Q)).toFunctor :=
    preUnit k A M W
  have h : IsModuleNatTrans D u.hom := by
    intro Y H
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ 𝟙 _ = Y.unmop.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp
  exact ModuleFunctor.isoMk u h (h.inv u)

def translationTensor (X Z : Q) : (T).obj X ⊗ (T).obj Z ≅ (T).obj (X ⊗ Z) := by
  let u : ((T).obj X ⊗ (T).obj Z).toFunctor ≅ ((T).obj (X ⊗ Z)).toFunctor :=
    preTensor k A M W (mop Z) (mop X)
  have h : IsModuleNatTrans D u.hom := by
    intro Y H
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = Y.unmop.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp
  exact ModuleFunctor.isoMk u h (h.inv u)

/-- Precomposing first by X and then by Z precomposes by X ∘ Z.
The associator gives the tensor map among equivariant endofunctors. -/
instance translations_monoidal : (T).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := translationUnit k A M W
  μIso := translationTensor k A M W
  μIso_hom_natural_left := by
    intro X Y f Z
    apply ModuleFunctor.Hom.ext
    ext H
    apply ModuleFunctor.Hom.ext
    ext m
    change H.obj.toFunctor.map (f.unmop.hom.hom.app _) ≫ 𝟙 _ =
      𝟙 _ ≫ H.obj.toFunctor.map (f.unmop.hom.hom.app _)
    simp
  μIso_hom_natural_right := by
    intro X Y Z f
    apply ModuleFunctor.Hom.ext
    ext H
    apply ModuleFunctor.Hom.ext
    ext m
    change H.obj.toFunctor.map (Z.unmop.obj.toFunctor.map (f.unmop.hom.hom.app m)) ≫ 𝟙 _ =
      𝟙 _ ≫ H.obj.toFunctor.map (Z.unmop.obj.toFunctor.map (f.unmop.hom.hom.app m))
    simp
  associativity := by
    intro X Y Z
    apply ModuleFunctor.Hom.ext
    ext H
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ 𝟙 _ ≫ H.obj.toFunctor.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := by
    intro X
    apply ModuleFunctor.Hom.ext
    ext H
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ H.obj.toFunctor.map (𝟙 _)
    simp
  right_unitality := by
    intro X
    apply ModuleFunctor.Hom.ext
    ext H
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ H.obj.toFunctor.map (𝟙 _)
    simp }

end CatLib.MixedRankOne
namespace CatLib.RestrictAction
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] (M : Type*) [Category* M] [MonoidalLeftAction B M]

/-- The unit comparison identifies the two identity module functors. -/
def moduleRestrictionUnitIso :
    letI := action e M
    𝟙_ (ModuleFunctor A M M) ≅
      (restriction e M M).obj (𝟙_ (ModuleFunctor B M M)) := by
  letI := action e M
  refine (ModuleFunctor.isoMk (F := ModuleFunctor.id A M)
    (G := restrict e (ModuleFunctor.id B M)) (Iso.refl (𝟭 M)) ?_ ?_) <;>
    intro a m <;> change _ ≫ 𝟙 _ = a ⊴ₗ (𝟙 m) ≫ _ <;>
    rw [Category.comp_id, actionHomRight_id, Category.id_comp] <;> rfl

/-- Restriction commutes with composition in diagrammatic order. -/
instance restriction_monoidal : (restriction e M M).Monoidal := by
  letI := action e M
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := moduleRestrictionUnitIso e M
    μIso F G := compIso e F G
    μIso_hom_natural_left := by
      intro F G f H
      apply ModuleFunctor.Hom.ext
      ext m
      change H.toFunctor.map (f.hom.app m) ≫ 𝟙 _ = 𝟙 _ ≫ H.toFunctor.map (f.hom.app m)
      simp
    μIso_hom_natural_right := by
      intro F G H f
      apply ModuleFunctor.Hom.ext
      ext m
      change f.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.app _
      simp
    associativity := by
      intro F G H
      apply ModuleFunctor.Hom.ext
      ext m
      change H.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := by
      intro F
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ = F.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp
    right_unitality := by
      intro F
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp }

end CatLib.RestrictAction
