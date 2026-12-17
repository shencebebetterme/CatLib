/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:24:43 +08:00
-/
module

public import CatLib.TwoCategory.Modules
public import Mathlib.CategoryTheory.Bicategory.SingleObj

/-! # The regular embedding of a delooping into module categories

Delooping the tensor equivalence `C ≌ EndMonoidal (ModCat.regular k C)`
gives a pseudofunctor from the one-object bicategory to the bicategory of
modules. Its local functor is an equivalence, taking `X` to right
translation by `X`. Every object in the target arises by a single
2-condensation from the image over an algebraically closed field of
characteristic zero.

These are the embedding and generation steps of the completion problem.
The universal property of a Cauchy completion is a separate assertion.
See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, §§1.3–1.4, and Décoppet, *The Morita Theory of Fusion
2-Categories*, §1.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
universe v u w

section
variable {B D E : Type*} [Bicategory B] [Bicategory D] [Bicategory E]

/-- Send the retract of `𝟙 Y` through `c.g ≫ c.f` to the retract of
`𝟙 (F.obj Y)` through `F.map c.g ≫ F.map c.f`. -/
def Condensation.map {X Y : B} (c : Condensation X Y) (F : Pseudofunctor B D) :
    Condensation (F.obj X) (F.obj Y) where
  f := F.map c.f
  g := F.map c.g
  retraction :=
    ((Retract.ofIso (F.mapId Y).symm).trans (c.retraction.map (F.mapFunctor Y Y))).trans
      (Retract.ofIso (F.mapComp c.g c.f))

/-- A pseudofunctor inducing equivalences `(X ⟶ Y) ≌ (F X ⟶ F Y)`
for which each target object is a 2-condensation of an image object. -/
structure CondensationEmbedding (B D : Type*) [Bicategory B] [Bicategory D] where
  /-- The given pseudofunctor `F : B ⥤ᵖ D`. -/
  functor : Pseudofunctor B D
  /-- On each hom category, `F.mapFunctor X Y` is an equivalence. -/
  onHom (X Y : B) : (functor.mapFunctor X Y).IsEquivalence
  /-- The identity of `Y` is a retract of a composite through some `F X`. -/
  condenses (Y : D) : ∃ X : B, Nonempty (Condensation (functor.obj X) Y)

namespace CondensationEmbedding

/-- A biequivalence yields an embedding by splitting the inverse
counit of each chosen object equivalence `F X ≌ Y`. -/
def ofBiequivalence (F : Biequivalence B D) : CondensationEmbedding B D where
  functor := F.functor
  onHom := F.isBiequivalence.onHom
  condenses Y := by
    obtain ⟨X, ⟨e⟩⟩ := F.isBiequivalence.onObjects Y
    exact ⟨X, ⟨Condensation.ofEquivalence e⟩⟩

/-- Compose the mapped condensation from `G (F X)` to `G Y` with the
one from `G Y` to `Z`. Hence these embeddings are closed under composition. -/
def comp (F : CondensationEmbedding B D) (G : CondensationEmbedding D E) :
    CondensationEmbedding B E where
  functor := F.functor.comp G.functor
  onHom X Y := by
    let := F.onHom X Y
    let := G.onHom (F.functor.obj X) (F.functor.obj Y)
    exact inferInstanceAs (F.functor.mapFunctor X Y ⋙
      G.functor.mapFunctor (F.functor.obj X) (F.functor.obj Y)).IsEquivalence
  condenses Z := by
    obtain ⟨Y, ⟨d⟩⟩ := G.condenses Z
    obtain ⟨X, ⟨c⟩⟩ := F.condenses Y
    exact ⟨X, ⟨(c.map G.functor).comp d⟩⟩

/-- Each `Y` splits a 2-condensation whose return composite is
isomorphic to the image of an endomorphism `e : X ⟶ X`. -/
theorem exists_comparison (F : CondensationEmbedding B D) (Y : D) :
    ∃ (X : B) (e : X ⟶ X) (c : Condensation (F.functor.obj X) Y),
      Nonempty (c.f ≫ c.g ≅ F.functor.map e) := by
  obtain ⟨X, ⟨c⟩⟩ := F.condenses Y
  let := F.onHom X X
  let T := F.functor.mapFunctor X X
  exact ⟨X, T.objPreimage (c.f ≫ c.g), c, ⟨(T.objObjPreimageIso _).symm⟩⟩

end CondensationEmbedding

end

section
open Functor.Monoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] {B : Type*} [Bicategory B]

/-- A strong monoidal functor `T : C ⥤ EndMonoidal X` specifies a
pseudofunctor from the delooping of `C`, with compositor `(μIso T f g).symm`. -/
def deloopAt (X : B) (T : C ⥤ EndMonoidal X) [T.Monoidal] :
    Pseudofunctor (MonoidalSingleObj C) B where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun _ => X) (fun _ _ => T)
  mapId _ := (εIso T).symm
  mapComp f g := (μIso T f g).symm
  map₂_whisker_left f _ _ η := map_whiskerLeft T f η
  map₂_whisker_right η h := map_whiskerRight T η h
  map₂_associator f g h := map_associator T f g h
  map₂_left_unitor f := map_leftUnitor T f
  map₂_right_unitor f := map_rightUnitor T f

/-- If `T` is a tensor equivalence, then `deloopAt X T` is locally an equivalence. -/
instance deloopAt_isEquivalence (X : B) (T : C ⥤ EndMonoidal X) [T.Monoidal]
    [T.IsEquivalence] (i j : MonoidalSingleObj C) :
    ((deloopAt X T).mapFunctor i j).IsEquivalence := inferInstanceAs T.IsEquivalence

/-- A condensation embedding from a one-object bicategory has a generating
object given by the image of `MonoidalSingleObj.star C`. -/
theorem CondensationEmbedding.generates (F : CondensationEmbedding (MonoidalSingleObj C) B) :
    Generates (F.functor.obj (MonoidalSingleObj.star C)) := by
  intro Y
  obtain ⟨X, ⟨c⟩⟩ := F.condenses Y
  cases X
  exact ⟨1, _, ⟨DirectSum.singleton _⟩, ⟨c⟩⟩

end

namespace ModCat
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MultifusionCategory k C]

/-- The regular pseudofunctor sends the unique object to `regular k C`
and `X : C` to the module endofunctor `m ↦ m ⊗ X`. -/
def embedding : Pseudofunctor (MonoidalSingleObj C) (ModCat.{v,u} k C) :=
  deloopAt (regular k C) (regularEnd k C).functor

@[simp] theorem embedding_obj (i : MonoidalSingleObj C) :
    (embedding k C).obj i = regular k C := rfl

/-- The hom functor of the regular embedding is the given tensor equivalence. -/
theorem embedding_mapFunctor (i j : MonoidalSingleObj C) :
    (embedding k C).mapFunctor i j = (regularEnd k C).functor := rfl

instance embedding_isEquivalence (i j : MonoidalSingleObj C) :
    ((embedding k C).mapFunctor i j).IsEquivalence :=
  inferInstanceAs (regularEnd k C).functor.IsEquivalence

section
open MonoidalCategory MonoidalLeftAction
local notation "pt" => MonoidalSingleObj.star C

/-- The embedding acts on a 2-cell `f` by left whiskering `m ◁ f`. -/
@[simp] theorem embedding_map₂_app {X Y : C} (f : X ⟶ Y) (m : C) :
    ((embedding k C).map₂ (a := pt) (b := pt) (f := X) (g := Y) f).hom.hom.app m =
      m ◁ f := rfl

/-- The unit comparison for right translation is the right unitor `ρ_ m`. -/
@[simp] theorem embedding_mapId_app (m : C) :
    ((embedding k C).mapId pt).hom.hom.hom.app m = (ρ_ m).hom := rfl

/-- The compositor at `m` is the inverse associator from `m ⊗ (X ⊗ Y)`
to `(m ⊗ X) ⊗ Y`. -/
@[simp] theorem embedding_mapComp_app (m X Y : C) :
    ((embedding k C).mapComp (a := pt) (b := pt) (c := pt) X Y).hom.hom.hom.app m =
      (α_ m X Y).inv := rfl

variable {k C} {M : ModCat.{v,u} k C}

/-- Postcomposing the embedded endomorphisms by `F` and evaluating at
the unit gives the functor `X ↦ F(𝟙_ C ⊗ X)`. -/
def orbit (F : regular k C ⟶ M) : C ⥤ M.carrier :=
  (embedding k C).mapFunctor pt pt ⋙ Bicategory.postcomp (regular k C) F ⋙
    (regularHom M).functor

/-- The orbit under precomposition agrees with the given action.
The component at `X` is `X ⊙ₗ F(𝟙_ C) ≅ F(X) ≅ F(𝟙_ C ⊗ X)`. -/
def orbitIso (F : regular k C ⟶ M) :
    actionRight C ((regularHom M).functor.obj F) ≅ orbit F :=
  (ModuleFunctor.forget.mapIso (ModuleFunctor.regularComparison F.obj)) ≪≫
    NatIso.ofComponents (fun X => F.obj.toFunctor.mapIso (λ_ X).symm) (by
      intro X Y f
      change F.obj.toFunctor.map f ≫ F.obj.toFunctor.map (λ_ Y).inv =
        F.obj.toFunctor.map (λ_ X).inv ≫ F.obj.toFunctor.map (𝟙_ C ◁ f)
      erw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_inv_naturality f]
      rfl)

/-- The orbit comparison also respects every module transformation
`η : F ⟶ G`, evaluated on the right at `𝟙_ C ⊗ X`. -/
theorem orbitIso_naturality {F G : regular k C ⟶ M} (η : F ⟶ G) (X : C) :
    (actionLeft M X).map ((regularHom M).functor.map η) ≫ (orbitIso G).hom.app X =
      (orbitIso F).hom.app X ≫ η.hom.hom.app (show C from 𝟙_ C ⊗ X) := by
  have nat : (actionLeft M X).map (η.hom.hom.app (𝟙_ C)) ≫
      (ModuleFunctor.regularComparison G.obj).hom.hom.app X =
      (ModuleFunctor.regularComparison F.obj).hom.hom.app X ≫ η.hom.hom.app X := by
    let F' : ModuleFunctor C C M := F.obj
    let G' : ModuleFunctor C C M := G.obj
    let a : F' ⟶ G' := η.hom
    change X ⊴ₗ a.hom.app (𝟙_ C) ≫ Functor.LaxLeftLinear.μₗ G'.toFunctor X (𝟙_ C) ≫
        G'.toFunctor.map (ρ_ X).hom =
      (Functor.LaxLeftLinear.μₗ F'.toFunctor X (𝟙_ C) ≫ F'.toFunctor.map (ρ_ X).hom) ≫ a.hom.app X
    rw [← Category.assoc, ← a.comm, Category.assoc, Category.assoc, a.hom.naturality]
  change (actionLeft M X).map (η.hom.hom.app (𝟙_ C)) ≫
      (ModuleFunctor.regularComparison G.obj).hom.hom.app X ≫ G.obj.toFunctor.map (λ_ X).inv =
    ((ModuleFunctor.regularComparison F.obj).hom.hom.app X ≫
      F.obj.toFunctor.map (λ_ X).inv) ≫ η.hom.hom.app (show C from 𝟙_ C ⊗ X)
  erw [← Category.assoc, nat, Category.assoc _ (η.hom.hom.app X) _,
    ← η.hom.hom.naturality (λ_ X).inv]
  exact (Category.assoc _ _ _).symm

end

/-- The regular embedding is locally an equivalence and its image
generates `ModCat k C` by 2-condensations. -/
def condensationEmbedding [IsAlgClosed k] [CharZero k] :
    CondensationEmbedding (MonoidalSingleObj C) (ModCat.{v,u} k C) where
  functor := embedding k C
  onHom := embedding_isEquivalence k C
  condenses M := ⟨MonoidalSingleObj.star C, regular_condenses k C M⟩

end ModCat
end CatLib.TwoCategory
