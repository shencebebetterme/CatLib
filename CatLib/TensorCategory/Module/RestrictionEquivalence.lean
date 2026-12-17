/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:08:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtendLineator

/-! # Changing the acting category by a tensor equivalence

The two conditions on the underlying functor, linearity and right
exactness, do not change. The extended lineator gives essential
surjectivity and the original module squares follow by naturality.
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] {M N : Type*} [Category* M] [Category* N]
    [MonoidalLeftAction B M] [MonoidalLeftAction B N]

section
variable (k : Type*) [Field k] [Abelian M] [Linear k M] [Abelian N] [Linear k N]

variable (M N) in
/-- Restriction of right exact linear module functors. -/
def restrictionExact :
    letI := action e M
    letI := action e N
    RightExactModuleFunctor B M N k ⥤ RightExactModuleFunctor A M N k := by
  letI := action e M
  letI := action e N
  exact (rightExactModuleFunctor A M N k).lift
    ((rightExactModuleFunctor B M N k).ι ⋙ restriction e M N) fun F => F.property

end

omit [MonoidalCategory A] [e.Monoidal] in
/-- Equivariance for an essentially surjective family of acting objects
implies equivariance for every acting object. -/
theorem comm_of_restrict [e.EssSurj] {F G : ModuleFunctor B M N}
    (a : F.toFunctor ⟶ G.toFunctor)
    (h : ∀ (X : A) (m : M), μₗ F.toFunctor (e.obj X) m ≫ a.app (e.obj X ⊙ₗ m) =
      e.obj X ⊴ₗ a.app m ≫ μₗ G.toFunctor (e.obj X) m) : IsModuleNatTrans B a := by
  intro Y m
  let i := e.objObjPreimageIso Y
  apply (cancel_epi (i.hom ⊵ₗ F.toFunctor.obj m)).mp
  rw [μₗ_naturality_left_assoc, a.naturality, ← Category.assoc, h, Category.assoc,
    ← action_exchange_assoc, μₗ_naturality_left]

variable [e.IsEquivalence]

/-- The original module structure is recovered on restriction. -/
def restrictExtendIso (F : letI := action e M; letI := action e N; ModuleFunctor A M N) :
    letI := action e M
    letI := action e N
    restrict e (extend e F) ≅ F := by
  letI := action e M
  letI := action e N
  refine ModuleFunctor.isoMk (Iso.refl F.toFunctor) ?_ ?_
  · intro X m
    change extendMap e F (e.obj X) m ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ μₗ F.toFunctor X m
    rw [Category.comp_id, actionHomRight_id, Category.id_comp]
    exact extendMap_obj e F X m
  · intro X m
    change μₗ F.toFunctor X m ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ extendMap e F (e.obj X) m
    rw [Category.comp_id, actionHomRight_id, Category.id_comp]
    exact (extendMap_obj e F X m).symm

variable (k : Type*) [Field k] [Abelian M] [Linear k M] [Abelian N] [Linear k N]

variable (M N) in
/-- The change of acting category along an equivalence induces an
equivalence on categories of module functors. -/
theorem restrictionExact_isEquivalence :
    letI := action e M
    letI := action e N
    (restrictionExact e M N k).IsEquivalence := by
  let := action e M
  let := action e N
  let R := restrictionExact e M N k
  let : R.Faithful := {
    map_injective := fun h => ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
      (congrArg (fun a => a.hom.hom) h)) }
  let : R.Full := {
    map_surjective := fun {F G} a =>
      ⟨ObjectProperty.homMk (show F.obj ⟶ G.obj from
        ⟨a.hom.hom, comm_of_restrict e (F := F.obj) (G := G.obj) a.hom.hom a.hom.comm⟩), rfl⟩ }
  let : R.EssSurj := {
    mem_essImage F := ⟨⟨extend e F.obj, F.property⟩,
      ⟨ObjectProperty.isoMk _ (restrictExtendIso e F.obj)⟩⟩ }
  exact (show R.IsEquivalence from {})

end CatLib.RestrictAction
