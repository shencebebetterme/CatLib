/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:37:12 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RightTranslations
public import CatLib.TensorCategory.Module.RightExactBimodule
public import CatLib.TensorCategory.ModuleCategory.AutomaticLinearity
public import CatLib.TwoCategory.Modules.Strict

/-! # The bicategory of finite bimodule categories

Keep both actions on each object and both lineators on each 1-cell.
Whiskering and composition act on the underlying natural transformations
exactly as for ordinary functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalOpposite TwoCategory
set_option backward.isDefEq.respectTransparency false

namespace BimoduleFunctor
open MonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory C D M] [MonoidalLeftAction C N] [MonoidalRightAction D N]
    [BimoduleCategory C D N]

/-- A bimodule transformation over an equality forces equality of both lineators. -/
theorem eq_of_over_eq {F G : BimoduleFunctor C D M N} (u : F ⟶ G)
    (e : F.toFunctor = G.toFunctor) (h : u.hom = eqToHom e) : F = G := by
  have l := ModuleFunctor.eq_of_over_eq u.asLeft e h
  have r := ModuleFunctor.eq_of_over_eq u.asRight e h
  cases F
  rename_i F L p
  cases G
  rename_i G R q
  change F = G at l
  subst G
  dsimp only [asRight] at r
  cases r
  rfl

end BimoduleFunctor

namespace FiniteBimoduleCategory
open MonoidalCategory
universe u v w s t
variable {k : Type w} [Field k] {C : Type s} {D : Type t} [Category.{v} C] [Category.{v} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]

/-- The two original lineators give horizontal composition, and the
bimodule isomorphisms over ordinary functor coherence supply the constraints. -/
@[instance_reducible]
def bicategoryOf {I : Type*} (A : I → Type u) [∀ i, Category.{v} (A i)]
    [∀ i, Abelian (A i)] [∀ i, Linear k (A i)]
    [∀ i, MonoidalLeftAction C (A i)] [∀ i, MonoidalRightAction D (A i)]
    [∀ i, BimoduleCategory C D (A i)] : Bicategory.{max v u,max v u s t} I where
  Hom M N := RightExactBimoduleFunctor k C D (A M) (A N)
  id M := ⟨BimoduleFunctor.id C D (A M),
    inferInstanceAs (PreservesFiniteColimits (𝟭 (A M))), inferInstanceAs ((𝟭 (A M)).Linear k)⟩
  comp F G := ⟨F.obj.comp G.obj, rightExactLinear_comp k _
    (F := F.obj.toFunctor) (G := G.obj.toFunctor) F.property G.property⟩
  homCategory M N := inferInstanceAs (Category (RightExactBimoduleFunctor k C D (A M) (A N)))
  whiskerLeft F _ _ η := ObjectProperty.homMk (BimoduleFunctor.whiskerLeft F.obj η.hom)
  whiskerRight η H := ObjectProperty.homMk (BimoduleFunctor.whiskerRight η.hom H.obj)
  associator F G H := ObjectProperty.isoMk _ (BimoduleFunctor.associator F.obj G.obj H.obj)
  leftUnitor F := ObjectProperty.isoMk _ (BimoduleFunctor.leftUnitor F.obj)
  rightUnitor F := ObjectProperty.isoMk _ (BimoduleFunctor.rightUnitor F.obj)
  whiskerLeft_id _ _ := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext rfl)
  whiskerLeft_comp _ _ _ _ _ _ := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext rfl)
  id_whiskerLeft η := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (show η.hom.hom = 𝟙 _ ≫ η.hom.hom ≫ 𝟙 _ by simp))
  comp_whiskerLeft F G _ _ η := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (show Functor.whiskerLeft (F.obj.toFunctor ⋙ G.obj.toFunctor) η.hom.hom = 𝟙 _ ≫
      Functor.whiskerLeft (F.obj.toFunctor ⋙ G.obj.toFunctor) η.hom.hom ≫ 𝟙 _ by simp))
  id_whiskerRight F G := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (Functor.whiskerRight_id' G.obj.toFunctor))
  comp_whiskerRight η θ H := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (Functor.whiskerRight_comp η.hom.hom θ.hom.hom H.obj.toFunctor))
  whiskerRight_id η := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (show η.hom.hom = 𝟙 _ ≫ η.hom.hom ≫ 𝟙 _ by simp))
  whiskerRight_comp η G H := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (show Functor.whiskerRight η.hom.hom (G.obj.toFunctor ⋙ H.obj.toFunctor) = 𝟙 _ ≫
      Functor.whiskerRight η.hom.hom (G.obj.toFunctor ⋙ H.obj.toFunctor) ≫ 𝟙 _ by simp))
  whisker_assoc F _ _ η H := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (Functor.whiskerRight_left F.obj.toFunctor η.hom.hom H.obj.toFunctor))
  whisker_exchange η θ := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (Functor.whiskerLeft_comp_whiskerRight η.hom.hom θ.hom.hom))
  pentagon F G H K := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (Functor.pentagon F.obj.toFunctor G.obj.toFunctor H.obj.toFunctor K.obj.toFunctor))
  triangle F G := ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext
    (Functor.triangle F.obj.toFunctor G.obj.toFunctor))

instance : Quiver (FiniteBimoduleCategory.{u,v} k C D) where
  Hom M N := RightExactBimoduleFunctor k C D M.carrier N.carrier

variable {M N P : FiniteBimoduleCategory.{u,v} k C D}

instance bicategory : Bicategory.{max v u,max v u s t}
    (FiniteBimoduleCategory.{u,v} k C D) := bicategoryOf (k := k) (C := C) (D := D) carrier

/-- A bimodule 2-cell is determined by the underlying natural transformation. -/
theorem hom_ext {F G : M ⟶ N} {η θ : F ⟶ G} (h : η.hom.hom = θ.hom.hom) : η = θ :=
  ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext h)

instance additive (F : M ⟶ N) : F.obj.toFunctor.Additive :=
  rightExactFunctor_le_additiveFunctor M.carrier N.carrier _ F.property.1

instance functorLinear (F : M ⟶ N) : F.obj.toFunctor.Linear k := F.property.2

variable (M N)
open MonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- Drop the right lineator and keep the left module functor. -/
def forgetLeft : (M ⟶ N) ⥤ RightExactModuleFunctor C M.carrier N.carrier k where
  obj F := ⟨F.obj.toModuleFunctor, F.property⟩
  map η := ObjectProperty.homMk η.hom.asLeft

/-- Keep the right module functor over the reversed tensor category. -/
def forgetRight : (M ⟶ N) ⥤ RightExactModuleFunctor Dᴹᵒᵖ M.carrier N.carrier k where
  obj F := ⟨F.obj.asRight, F.property⟩
  map η := ObjectProperty.homMk η.hom.asRight

instance homPreadditive : Preadditive (M ⟶ N) :=
  inferInstanceAs (Preadditive (RightExactBimoduleFunctor k C D M.carrier N.carrier))

instance homLinear : Linear k (M ⟶ N) :=
  inferInstanceAs (Linear k (RightExactBimoduleFunctor k C D M.carrier N.carrier))

end FiniteBimoduleCategory

namespace FiniteSemisimpleBimoduleCategory
universe u v w s t
variable {k : Type w} [Field k] {C : Type s} {D : Type t} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D]

instance : Quiver (FiniteSemisimpleBimoduleCategory.{u,v} k C D) where
  Hom M N := RightExactBimoduleFunctor k C D M.carrier N.carrier

variable {M N P : FiniteSemisimpleBimoduleCategory.{u,v} k C D}

/-- The left lineator already forces a bimodule functor to be additive
and linear. Semisimplicity then gives exactness. -/
def homOf (F : BimoduleFunctor C D M.carrier N.carrier) : M ⟶ N := by
  let := M.linearModule
  let := N.linearModule
  exact ⟨F, F.toModuleFunctor.rightExact_of_semisimple k M.semisimple⟩

instance bicategory : Bicategory.{max v u,max v u s t}
    (FiniteSemisimpleBimoduleCategory.{u,v} k C D) :=
  FiniteBimoduleCategory.bicategoryOf (k := k) (C := C) (D := D) carrier

open Bicategory

@[simp] theorem id_obj (M : FiniteSemisimpleBimoduleCategory.{u,v} k C D) :
    (𝟙 M : M ⟶ M).obj = BimoduleFunctor.id C D M.carrier := rfl

@[simp] theorem comp_obj (F : M ⟶ N) (G : N ⟶ P) :
    (F ≫ G).obj = F.obj.comp G.obj := rfl

@[simp] theorem whiskerLeft_hom (F : M ⟶ N) {G H : N ⟶ P} (η : G ⟶ H) :
    (F ◁ η).hom = BimoduleFunctor.whiskerLeft F.obj η.hom := rfl

@[simp] theorem whiskerRight_hom {F G : M ⟶ N} (η : F ⟶ G) (H : N ⟶ P) :
    (η ▷ H).hom = BimoduleFunctor.whiskerRight η.hom H.obj := rfl

/-- A bimodule 2-cell is determined by the underlying natural transformation. -/
theorem hom_ext {F G : M ⟶ N} {η θ : F ⟶ G} (h : η.hom.hom = θ.hom.hom) : η = θ :=
  ObjectProperty.hom_ext _ (BimoduleFunctor.Hom.ext h)

instance additive (F : M ⟶ N) : F.obj.toFunctor.Additive :=
  rightExactFunctor_le_additiveFunctor M.carrier N.carrier _ F.property.1

instance functorLinear (F : M ⟶ N) : F.obj.toFunctor.Linear k := F.property.2

private theorem over_eq {F G : M ⟶ N} (i : F ≅ G) (e : F.obj.toFunctor = G.obj.toFunctor)
    (h : i.hom.hom.hom = eqToHom e) : ∃ p : F = G, i = eqToIso p := by
  have a : F.obj = G.obj := BimoduleFunctor.eq_of_over_eq i.hom.hom e h
  have p : F = G := by cases F; cases G; congr
  subst G
  exact ⟨rfl, Iso.ext (hom_ext h)⟩

/-- The associator and both unitors of bimodule functors lie over the
identity of the underlying ordinary functors, so composition is strict. -/
instance strict : Strict (FiniteSemisimpleBimoduleCategory.{u,v} k C D) where
  id_comp F := (over_eq (λ_ F) rfl rfl).choose
  comp_id F := (over_eq (ρ_ F) rfl rfl).choose
  assoc F G H := (over_eq (α_ F G H) rfl rfl).choose
  leftUnitor_eqToIso F := (over_eq (λ_ F) rfl rfl).choose_spec
  rightUnitor_eqToIso F := (over_eq (ρ_ F) rfl rfl).choose_spec
  associator_eqToIso F G H := (over_eq (α_ F G H) rfl rfl).choose_spec

variable (M N)
open MonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- Drop the right lineator and keep the left module functor. -/
def forgetLeft : (M ⟶ N) ⥤ RightExactModuleFunctor C M.carrier N.carrier k :=
  FiniteBimoduleCategory.forgetLeft M.toFinite N.toFinite

/-- Keep the right module functor over the reversed tensor category. -/
def forgetRight : (M ⟶ N) ⥤ RightExactModuleFunctor Dᴹᵒᵖ M.carrier N.carrier k :=
  FiniteBimoduleCategory.forgetRight M.toFinite N.toFinite

instance : (forgetLeft M N).Faithful where
  map_injective h := hom_ext (congrArg (·.hom.hom) h)

instance : (forgetRight M N).Faithful where
  map_injective h := hom_ext (congrArg (·.hom.hom) h)

/-- Forget both actions on an object. -/
def toTwoVect : TwoVect.{v,u} k := TwoVect.of k M.carrier M.semisimple

/-- Forget both lineators. -/
def forget : (M ⟶ N) ⥤ (M.toTwoVect ⟶ N.toTwoVect) where
  obj F := ⟨F.obj.toFunctor, F.property⟩
  map η := ObjectProperty.homMk η.hom.hom

instance : (forget M N).Faithful where
  map_injective h := hom_ext (congrArg (·.hom) h)

attribute [local instance] linearModule

local instance rightAdditive (Y : D) :
    (MonoidalRightAction.actionRight M.carrier Y).Additive :=
  rightExactFunctor_le_additiveFunctor M.carrier M.carrier _ (M.rightBy Y).1

local instance rightLinear (Y : D) :
    (MonoidalRightAction.actionRight M.carrier Y).Linear k := (M.rightBy Y).2

instance homPreadditive : Preadditive (M ⟶ N) :=
  inferInstanceAs (Preadditive (RightExactBimoduleFunctor k C D M.carrier N.carrier))

instance homLinear : Linear k (M ⟶ N) :=
  inferInstanceAs (Linear k (RightExactBimoduleFunctor k C D M.carrier N.carrier))

instance : (forget M N).Additive where map_add := by intros; rfl
instance : (forget M N).Linear k where map_smul := by intros; rfl

variable {M N}

/-- The components on simple representatives determine every bimodule 2-cell. -/
theorem cell_ext {F G : M ⟶ N} {η θ : F ⟶ G}
    (h : ∀ i : SimpleClass M.carrier, η.hom.hom.app i.rep = θ.hom.hom.app i.rep) : η = θ :=
  (forget M N).map_injective (TwoVect.cell_ext h)

/-- The forgetful linear map embeds bimodule transformations into the
finite-dimensional space of ordinary natural transformations. -/
instance finite_cells (F G : M ⟶ N) : Module.Finite k (F ⟶ G) :=
  Module.Finite.of_injective ((forget M N).mapLinearMap k (X := F) (Y := G))
    (forget M N).map_injective

instance locallyLinear : LocallyLinear k (FiniteSemisimpleBimoduleCategory.{u,v} k C D) where
  whiskerLeft_add _ _ _ _ _ := rfl
  add_whiskerRight η θ F := by
    apply hom_ext
    apply NatTrans.ext
    funext m
    exact F.obj.toFunctor.map_add (f := η.hom.hom.app m) (g := θ.hom.hom.app m)
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight r η F := by
    apply hom_ext
    apply NatTrans.ext
    funext m
    exact F.obj.toFunctor.map_smul r (η.hom.hom.app m)

end FiniteSemisimpleBimoduleCategory
end CatLib
