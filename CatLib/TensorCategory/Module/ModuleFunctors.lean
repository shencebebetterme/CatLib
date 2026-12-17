/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.Basic
public import CatLib.CategoryTheory.Abelian.Deligne
public import CatLib.TensorCategory.Laws
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Module functors, their natural transformations, and the dual category -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open MonoidalLeftAction
open CategoryTheory.Functor CategoryTheory.Functor.LaxLeftLinear CategoryTheory.Functor.OplaxLeftLinear
open CategoryTheory.Limits

namespace CatLib

variable (C : Type*) [Category* C] [MonoidalCategory C]
variable (M N : Type*) [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- A module functor in EGNO 7.2.1, with its chosen pair of mutually inverse lineators. -/
structure ModuleFunctor where
  /-- The functor between the categories on which `C` acts. -/
  toFunctor : M ⥤ N
  /-- The coherent lineator intertwines the two specified actions. -/
  [linear : toFunctor.LeftLinear C]

attribute [instance] ModuleFunctor.linear

namespace ModuleFunctor

variable {C M N}

/-- The underlying natural transformation commutes with every component of the lineator. -/
structure Hom (F G : ModuleFunctor C M N) where
  /-- The transformation between the underlying functors. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- The square of EGNO 7.2.2. -/
  comm : IsModuleNatTrans C hom

@[ext] theorem Hom.ext {F G : ModuleFunctor C M N} {f g : Hom F G} (h : f.hom = g.hom) :
    f = g := by cases f; cases g; congr

instance : Category (ModuleFunctor C M N) where
  Hom := Hom
  id F := ⟨𝟙 _, fun X m ↦ by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun X m ↦ by
    simp only [NatTrans.comp_app, actionHomRight_comp]
    rw [← Category.assoc, f.comm X m, Category.assoc, g.comm X m, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Forget lineators. This is faithful; fullness would impose no equivariance on transformations. -/
def forget : ModuleFunctor C M N ⥤ (M ⥤ N) where
  obj F := F.toFunctor
  map f := f.hom

instance : (forget (C := C) (M := M) (N := N)).Faithful where
  map_injective := Hom.ext

variable (C M) in
/-- The identity module functor has the identity as every component of its lineator. -/
def id : ModuleFunctor C M M where
  toFunctor := 𝟭 M
  linear := { μₗ := fun _ _ ↦ 𝟙 _
              δₗ := fun _ _ ↦ 𝟙 _
              μₗ_comp_δₗ := by intros; simp
              δₗ_comp_μₗ := by intros; simp }

variable {P : Type*} [Category* P] [MonoidalLeftAction C P]

/-- Composition of module functors. The lineator first passes through `G`, then through
`F` inside `G`, in the action direction `X ⊙ G(F(m)) ⟶ G(F(X ⊙ m))`. -/
def comp (F : ModuleFunctor C M N) (G : ModuleFunctor C N P) : ModuleFunctor C M P where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  linear := {
    μₗ := fun X m ↦ μₗ G.toFunctor X (F.toFunctor.obj m) ≫ G.toFunctor.map (μₗ F.toFunctor X m)
    δₗ := fun X m ↦ G.toFunctor.map (δₗ F.toFunctor X m) ≫ δₗ G.toFunctor X (F.toFunctor.obj m)
    μₗ_naturality_left := by
      intros
      simp only [Functor.comp_map, Functor.comp_obj, Category.assoc, μₗ_naturality_left_assoc,
        ← G.toFunctor.map_comp, μₗ_naturality_left]
    μₗ_naturality_right := by
      intros
      simp only [Functor.comp_map, Functor.comp_obj, Category.assoc, μₗ_naturality_right_assoc,
        ← G.toFunctor.map_comp, μₗ_naturality_right]
    δₗ_naturality_left := by
      intros
      simp only [Functor.comp_map, Functor.comp_obj, Category.assoc]
      rw [← Category.assoc (G.toFunctor.map _) (G.toFunctor.map _), ← G.toFunctor.map_comp,
        δₗ_naturality_left, G.toFunctor.map_comp, Category.assoc, δₗ_naturality_left]
    δₗ_naturality_right := by
      intros
      simp only [Functor.comp_map, Functor.comp_obj, Category.assoc]
      rw [← Category.assoc (G.toFunctor.map _) (G.toFunctor.map _), ← G.toFunctor.map_comp,
        δₗ_naturality_right, G.toFunctor.map_comp, Category.assoc, δₗ_naturality_right]
    μₗ_associativity := by
      intros
      simp only [Functor.comp_map, Functor.comp_obj, Category.assoc, actionHomRight_comp,
        μₗ_naturality_right_assoc, ← G.toFunctor.map_comp, μₗ_associativity]
      simp only [G.toFunctor.map_comp, μₗ_associativity_assoc]
    δₗ_associativity := by
      intros
      simp only [Functor.comp_map, Functor.comp_obj, Category.assoc, actionHomRight_comp,
        δₗ_associativity]
      rw [← Category.assoc (G.toFunctor.map _) (G.toFunctor.map _), ← G.toFunctor.map_comp,
        δₗ_associativity]
      simp only [G.toFunctor.map_comp, Category.assoc, δₗ_naturality_right_assoc]
    μₗ_unitality := by
      intros
      simp only [Functor.comp_map, Functor.comp_obj, Category.assoc, ← G.toFunctor.map_comp,
        ← μₗ_unitality]
    δₗ_unitality_inv := by
      intros
      simp only [Functor.comp_map, Functor.comp_obj]
      rw [← Category.assoc, ← G.toFunctor.map_comp, ← δₗ_unitality_inv, ← δₗ_unitality_inv]
    μₗ_comp_δₗ := by
      intros
      simp only [Category.assoc]
      rw [← Category.assoc (G.toFunctor.map _) (G.toFunctor.map _), ← G.toFunctor.map_comp]
      simp
    δₗ_comp_μₗ := by intros; simp [← G.toFunctor.map_comp, Category.assoc] }

/-- The composite lineator on one object. -/
theorem comp_lineator (F : ModuleFunctor C M N) (G : ModuleFunctor C N P) (X : C) (m : M) :
    μₗ (F.comp G).toFunctor X m = μₗ G.toFunctor X (F.toFunctor.obj m) ≫
      G.toFunctor.map (μₗ F.toFunctor X m) := rfl

/-- The identity functor's lineator on one object. -/
theorem id_lineator (X : C) (m : M) : μₗ (id C M).toFunctor X m = 𝟙 _ := rfl

/-- Whisker a module transformation on the left in diagrammatic composition order. -/
def whiskerLeft (F : ModuleFunctor C M N) {G H : ModuleFunctor C N P} (a : G ⟶ H) :
    F.comp G ⟶ F.comp H where
  hom := Functor.whiskerLeft F.toFunctor a.hom
  comm X m := by
    change (μₗ G.toFunctor X (F.toFunctor.obj m) ≫ G.toFunctor.map (μₗ F.toFunctor X m)) ≫ a.hom.app _ =
      X ⊴ₗ a.hom.app (F.toFunctor.obj m) ≫ μₗ H.toFunctor X (F.toFunctor.obj m) ≫ H.toFunctor.map (μₗ F.toFunctor X m)
    rw [Category.assoc, a.hom.naturality, ← Category.assoc, a.comm X (F.toFunctor.obj m), Category.assoc]

/-- Whisker a module transformation by an outer module functor. -/
def whiskerRight {F F' : ModuleFunctor C M N} (a : F ⟶ F') (G : ModuleFunctor C N P) :
    F.comp G ⟶ F'.comp G where
  hom := Functor.whiskerRight a.hom G.toFunctor
  comm X m := by
    change (_ ≫ G.toFunctor.map (μₗ F.toFunctor X m)) ≫ G.toFunctor.map (a.hom.app _) =
      X ⊴ₗ G.toFunctor.map (a.hom.app m) ≫ _ ≫ G.toFunctor.map (μₗ F'.toFunctor X m)
    simp only [Category.assoc, μₗ_naturality_right_assoc, ← G.toFunctor.map_comp]
    rw [a.comm X m]

/-- An underlying natural isomorphism with equivariant components in each direction is
an isomorphism in the module functor category. -/
def isoMk {F G : ModuleFunctor C M N} (e : F.toFunctor ≅ G.toFunctor)
    (h : IsModuleNatTrans C e.hom) (h' : IsModuleNatTrans C e.inv) : F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, h'⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- The monoidal structure on module endofunctors in Mathlib diagrammatic order.
The dual tensor category uses the monoidal opposite to recover usual function composition. -/
instance instMonoidalStruct : MonoidalCategoryStruct (ModuleFunctor C M M) where
  tensorObj := comp
  whiskerLeft X _ _ f := whiskerLeft X f
  whiskerRight f Y := whiskerRight f Y
  tensorUnit := id C M
  associator F G H := isoMk (F := (F.comp G).comp H) (G := F.comp (G.comp H)) (Functor.associator F.toFunctor G.toFunctor H.toFunctor)
    (by intro X m; simp only [comp_lineator]; dsimp [comp]; simp) (by intro X m; simp only [comp_lineator]; dsimp [comp]; simp)
  leftUnitor F := isoMk (F := (id C M).comp F) (G := F) (Functor.leftUnitor F.toFunctor)
    (by intro X m; simp only [comp_lineator, id_lineator]; dsimp [comp, id]; simp) (by intro X m; simp only [comp_lineator, id_lineator]; dsimp [comp, id]; simp)
  rightUnitor F := isoMk (F := F.comp (id C M)) (G := F) (Functor.rightUnitor F.toFunctor)
    (by intro X m; simp only [comp_lineator, id_lineator]; dsimp [comp, id]; simp) (by intro X m; simp only [comp_lineator, id_lineator]; dsimp [comp, id]; simp)

attribute [local instance] endofunctorMonoidalCategory

/-- Forgetting the action commutes with composition, so monoidal coherence follows
by faithfulness from the monoidal category of endofunctors. -/
instance : MonoidalCategory (ModuleFunctor C M M) :=
  Monoidal.induced (forget (C := C) (M := M) (N := M))
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := by intro X Y Z f; ext m; change f.hom.app _ = 𝟙 _ ≫ f.hom.app _ ≫ 𝟙 _; simp
      whiskerRight_eq := by intro X Y f Z; ext m; change Z.toFunctor.map (f.hom.app m) = 𝟙 _ ≫ Z.toFunctor.map (f.hom.app m) ≫ 𝟙 _; simp
      tensorHom_eq := by
        intro F G H K f g
        ext m
        change H.toFunctor.map (f.hom.app m) ≫ g.hom.app _ = 𝟙 _ ≫ (f.hom ◫ g.hom).app m ≫ 𝟙 _
        simp
      associator_eq := by
        intro X Y Z
        simp [MonoidalCategory.tensorIso]
        ext m
        change 𝟙 (Z.toFunctor.obj (Y.toFunctor.obj (X.toFunctor.obj m))) =
          𝟙 _ ≫ Z.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ (𝟙 X.toFunctor ◫ 𝟙 (Y.toFunctor ⋙ Z.toFunctor)).app m ≫ 𝟙 _
        simp
      leftUnitor_eq := by
        intro X
        simp [MonoidalCategory.tensorIso]
        ext m
        change 𝟙 _ = 𝟙 _ ≫ X.toFunctor.map (𝟙 _) ≫ 𝟙 _
        simp
      rightUnitor_eq := by
        intro X
        simp [MonoidalCategory.tensorIso]
        ext m
        change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp }

end ModuleFunctor

variable (k : Type*) [Field k] [Abelian M] [Abelian N] [Linear k M] [Linear k N]

/-- The object condition defining the subcategory `Fun_C(M,N)` of EGNO §7.11:
right exact, linear module functors. -/
def rightExactModuleFunctor : ObjectProperty (ModuleFunctor C M N) :=
  fun F ↦ rightExactLinear k M N F.toFunctor

/-- Right exact linear module functors and their module natural transformations. -/
abbrev RightExactModuleFunctor := (rightExactModuleFunctor C M N k).FullSubcategory

instance : (rightExactModuleFunctor C M M k).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 M)), inferInstanceAs ((𝟭 M).Linear k)⟩
  prop_tensor _ _ hF hG := rightExactLinear_comp k M hF hG

/-- EGNO 7.12.2. The dual category has underlying right exact `k`-linear module
endofunctors, with `F ⊗ G = F ∘ G` in book order. -/
abbrev DualModuleCategory := (RightExactModuleFunctor C M M k)ᴹᵒᵖ

/-- Definition 7.12.9. Every simple summand of the tensor unit acts nontrivially.
A retraction exhibits the summand, and its action must take some object to a nonzero one. -/
def IsFaithfulModuleCategory [Abelian C] : Prop :=
  ∀ (U : C) [Simple U], Nonempty (Retract U (𝟙_ C)) → ∃ m : M, ¬ IsZero (U ⊙ₗ m)

/-- A module equivalence in §7.2 is a module functor inducing an equivalence on the
underlying categories. Taking `M = N` gives a module autoequivalence. -/
structure ModuleEquivalence (C M N : Type*) [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    extends ModuleFunctor C M N where
  /-- The underlying functor is fully faithful and essentially surjective. -/
  [isEquivalence : toFunctor.IsEquivalence]

attribute [instance] ModuleEquivalence.isEquivalence

section LinearActions

variable [Abelian C] [Linear k C]

/-- A linear module category is locally finite over `k`. For the action `(X,m) ↦ X ⊙ₗ m`,
both `X ⊙ₗ (−)` and `(−) ⊙ₗ m` are additive and `k`-linear on morphisms, and
`(−) ⊙ₗ m` is exact (EGNO Definition 7.3.1). -/
class LinearModuleCategory extends LocallyFinite k M where
  /-- Fix an acting object. The functor on the module category is additive. -/
  additive_left (X : C) : (MonoidalLeftAction.actionLeft M X).Additive
  /-- Fix an acting object. Its action respects scalars. -/
  linear_left (X : C) : (MonoidalLeftAction.actionLeft M X).Linear k
  /-- Fix a module object. The action from `C` respects scalars. -/
  linear_right (m : M) : (MonoidalLeftAction.actionRight C m).Linear k
  /-- Exactness in the first variable includes preservation of finite limits. -/
  leftExact_right (m : M) : PreservesFiniteLimits (MonoidalLeftAction.actionRight C m)
  /-- Finite colimits give its right exactness and additivity. -/
  rightExact_right (m : M) : PreservesFiniteColimits (MonoidalLeftAction.actionRight C m)

attribute [instance] LinearModuleCategory.additive_left LinearModuleCategory.linear_left
  LinearModuleCategory.linear_right LinearModuleCategory.leftExact_right
  LinearModuleCategory.rightExact_right

/-- Lemma 7.6.1. Acting with a projective presentation of the tensor unit gives
a projective presentation of each module object. -/
theorem enoughProjectives_of_exactModuleAction [EnoughProjectives C]
    [LinearModuleCategory C M k] (h : IsExactModuleAction C M) : EnoughProjectives M where
  presentation m := by
    let F := MonoidalLeftAction.actionRight C m
    let : F.PreservesEpimorphisms := inferInstanceAs
      (MonoidalLeftAction.actionRight C m).PreservesEpimorphisms
    let P := Projective.over (𝟙_ C)
    let e : F.obj (𝟙_ C) ≅ m := λₗ[C] m
    exact ⟨{ p := F.obj P
             projective := h P inferInstance m
             f := F.map (Projective.π (𝟙_ C)) ≫ e.hom
             epi := epi_comp (F.map (Projective.π (𝟙_ C))) e.hom }⟩

end LinearActions

section CategoricalMorita

universe uM vM

variable {C} [Abelian C] [Linear k C]
variable {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
open MonoidalOpposite

/-- For a fixed module category `M`, the Morita comparison of EGNO 7.12.17 is a
strong monoidal equivalence from the reverse tensor category of `D` to the dual of
`C` acting on `M`. Its linearity is recorded on each component natural transformation. -/
structure MoritaDualEquivalence (M : Type*) [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] where
  /-- `D` with its tensor order reversed is equivalent to module endofunctors. -/
  equiv : Dᴹᵒᵖ ≌ DualModuleCategory C M k
  /-- The equivalence respects the tensor unit and multiplication by coherent isomorphisms. -/
  [monoidal : equiv.functor.Monoidal]
  /-- Components of the comparison respect all `k`-linear combinations of maps. -/
  linear {X Y : D} (r : k) (f g : X ⟶ Y) (m : M) :
    (equiv.functor.map ((r • f + g).mop)).unmop.hom.hom.app m =
      r • (equiv.functor.map f.mop).unmop.hom.hom.app m +
        (equiv.functor.map g.mop).unmop.hom.hom.app m

attribute [instance] MoritaDualEquivalence.monoidal

/-- Definition 7.12.17. There is an exact module category realizing the tensor
equivalence `Dʳᵉᵛ ≌ Fun_C(M,M)`. Its object and morphism universes are independent
parameters. This definition states the module-category criterion directly. -/
def AreCategoricallyMoritaEquivalent (C D : Type*) [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] : Prop :=
  ∃ (M : Type uM) (_ : Category.{vM} M) (_ : Abelian M) (_ : Linear k M)
    (_ : MonoidalLeftAction C M),
    LinearModuleCategory C M k ∧ IsExactModuleAction C M ∧
      Nonempty (MoritaDualEquivalence (C := C) (D := D) k M)

end CategoricalMorita

end CatLib
