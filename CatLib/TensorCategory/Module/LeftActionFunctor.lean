/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:18:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.LeftActionMonad
public import CatLib.TensorCategory.Module.TransportActions
public import CatLib.TensorCategory.Module.BimoduleCategory

/-! # Functoriality of modules in an acting category

A left module functor sends `(m,a)` to `(F(m), F(a) ∘ μ_{A,m})`.
Equivariant transformations act by their original components. For a
bimodule category this transports the commuting right action to left
`A`-modules in the category.
-/

@[expose] public section
noncomputable section
namespace CatLib.LeftActionModules
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] (A : C) [MonObj A]

/-- The functor induced on `A`-modules by a lax module functor, with action
`A · F(m) → F(A · m) → F(m)`. -/
def mapFunctor (F : M ⥤ N) [F.LaxLeftLinear C] : LeftActionModules M A ⥤ LeftActionModules N A where
  obj m := by
    letI := action m
    letI := ModuleFunctor.mapModObj F A m.A
    exact ofAction (F.obj m.A)
  map {m n} f := {
    f := F.map f.f
    h := by
      change A ⊴ₗ F.map f.f ≫ μₗ F A n.A ≫ F.map n.a = (μₗ F A m.A ≫ F.map m.a) ≫ F.map f.f
      rw [μₗ_naturality_right_assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
      exact congrArg (fun g => μₗ F A m.A ≫ F.map g) f.h }
  map_id _ := Monad.Algebra.Hom.ext (F.map_id _)
  map_comp f g := Monad.Algebra.Hom.ext (F.map_comp f.f g.f)

/-- An equivariant transformation induces an `A`-linear transformation with
components `η_m`. -/
def mapTransformation {F G : ModuleFunctor C M N} (a : F ⟶ G) :
    mapFunctor A F.toFunctor ⟶ mapFunctor A G.toFunctor where
  app m := {
    f := a.hom.app m.A
    h := by
      change A ⊴ₗ a.hom.app m.A ≫ μₗ _ A m.A ≫ G.toFunctor.map m.a =
        (μₗ _ A m.A ≫ F.toFunctor.map m.a) ≫ a.hom.app m.A
      rw [Category.assoc, a.hom.naturality, ← Category.assoc, ← a.comm, Category.assoc] }
  naturality _ _ f := Monad.Algebra.Hom.ext (a.hom.naturality f.f)

/-- Taking left `A`-modules is functorial on module functors and their transformations. -/
def map : ModuleFunctor C M N ⥤ (LeftActionModules M A ⥤ LeftActionModules N A) where
  obj F := mapFunctor A F.toFunctor
  map a := mapTransformation A a
  map_id _ := rfl
  map_comp a b := by apply NatTrans.ext; funext m; apply Monad.Algebra.Hom.ext; rfl

/-- The identity induces the identity on algebra modules. -/
def mapId (M : Type*) [Category* M] [MonoidalLeftAction C M] :
    𝟭 (LeftActionModules M A) ≅ (map A).obj (ModuleFunctor.id C M) :=
    NatIso.ofComponents (fun m => Monad.Algebra.isoMk (by exact Iso.refl m.A) (by
      change A ⊴ₗ 𝟙 _ ≫ 𝟙 _ ≫ m.a = m.a ≫ 𝟙 _
      simp)) (fun f => Monad.Algebra.Hom.ext (by change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f; simp))

/-- The induced functor respects composition, including between different module categories. -/
def mapComp {P : Type*} [Category* P] [MonoidalLeftAction C P]
    (F : ModuleFunctor C M N) (G : ModuleFunctor C N P) :
    (map A).obj F ⋙ (map A).obj G ≅ (map A).obj (F.comp G) :=
    NatIso.ofComponents (fun m => Monad.Algebra.isoMk (Iso.refl _) (by
      change A ⊴ₗ 𝟙 _ ≫ (μₗ G.toFunctor A _ ≫ G.toFunctor.map (μₗ F.toFunctor A _)) ≫
        G.toFunctor.map (F.toFunctor.map m.a) =
        (μₗ G.toFunctor A _ ≫ G.toFunctor.map (μₗ F.toFunctor A _ ≫ F.toFunctor.map m.a)) ≫ 𝟙 _
      simp)) (fun f => Monad.Algebra.Hom.ext (by
        change G.toFunctor.map (F.toFunctor.map f.f) ≫ 𝟙 _ = 𝟙 _ ≫ G.toFunctor.map (F.toFunctor.map f.f)
        simp))

attribute [local instance] endofunctorMonoidalCategory

/-- Lifting a composite of module functors agrees with composing the lifted
functors. The comparison is the identity on carriers. -/
instance : (map (M := M) (N := M) A).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := mapId A M
    μIso := mapComp A
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  all_goals intros; ext m
  all_goals dsimp [mapId, mapComp, map, mapTransformation, mapFunctor, ModuleFunctor.whiskerLeft,
    ModuleFunctor.whiskerRight, ModuleFunctor.comp, ModuleFunctor.isoMk, ModuleFunctor.id]
  all_goals simp [ofAction]
  all_goals rfl

section RightAction
variable {D : Type*} [Category* D] [MonoidalCategory D] [MonoidalRightAction D M] [b : BimoduleCategory C D M]

/-- Right translation of a left module by `Y` has carrier `m · Y` and
action `A · (m · Y) → (A · m) · Y → m · Y`. -/
@[instance_reducible] def rightAction : MonoidalRightAction D (LeftActionModules M A) :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (b.rightTranslations ⋙ map A)

end RightAction
end CatLib.LeftActionModules
