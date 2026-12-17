/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:55:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactPair

/-! # Dominance implies fullness of the dual (EGNO 7.17.4)

For a natural transformation of module functors, the lineator square
descends along quotients and restricts to subobjects of acting objects.
Thus its validity on the image of a dominant functor suffices. Only
exactness of the action in the acting variable is used here.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C D M N : Type*} [Category* C] [Category* D] [MonoidalCategory D]
    [Category* M] [Category* N] [MonoidalLeftAction D M] [MonoidalLeftAction D N]

/-- A lineator transports monomorphisms arising from the action to
monomorphisms, even if the module functor itself is only right exact. -/
theorem RestrictAction.mono_map_action [∀ n : N, (actionRight D n).PreservesMonomorphisms]
    (Q : ModuleFunctor D M N) {S Y : D} (i : S ⟶ Y) [Mono i] (m : M) :
    Mono (Q.toFunctor.map (i ⊵ₗ m)) := by
  let L := Q.toFunctor
  have e : L.map (i ⊵ₗ m) = inv (μₗ L S m) ≫ i ⊵ₗ L.obj m ≫ μₗ L Y m := by
    rw [μₗ_naturality_left, IsIso.inv_hom_id_assoc]
  let : Mono (i ⊵ₗ L.obj m) := inferInstanceAs (Mono ((actionRight D (L.obj m)).map i))
  rw [e]
  infer_instance

/-- Equivariance is determined by its restriction to a dominant family. -/
theorem RestrictAction.comm_of_dominant (F : C ⥤ D) (dom : IsDominant F)
    [∀ n : N, (actionRight D n).PreservesMonomorphisms]
    [∀ n : N, (actionRight D n).PreservesEpimorphisms]
    {P Q : ModuleFunctor D M N} (a : P.toFunctor ⟶ Q.toFunctor)
    (h : ∀ (X : C) (m : M), μₗ P.toFunctor (F.obj X) m ≫ a.app (F.obj X ⊙ₗ m) =
      F.obj X ⊴ₗ a.app m ≫ μₗ Q.toFunctor (F.obj X) m) : IsModuleNatTrans D a := by
  intro Y m
  obtain ⟨X, S, i, p, mi, ep⟩ := dom Y
  have hs : μₗ P.toFunctor S m ≫ a.app (S ⊙ₗ m) =
      S ⊴ₗ a.app m ≫ μₗ Q.toFunctor S m := by
    let := mono_map_action Q i m
    apply (cancel_mono (Q.toFunctor.map (i ⊵ₗ m))).mp
    rw [Category.assoc, Category.assoc, ← a.naturality, ← μₗ_naturality_left_assoc,
      h, ← μₗ_naturality_left, ← action_exchange_assoc]
  let : Epi (p ⊵ₗ P.toFunctor.obj m) :=
    inferInstanceAs (Epi ((actionRight D (P.toFunctor.obj m)).map p))
  apply (cancel_epi (p ⊵ₗ P.toFunctor.obj m)).mp
  rw [μₗ_naturality_left_assoc, a.naturality, ← Category.assoc, hs, Category.assoc,
    ← action_exchange_assoc, μₗ_naturality_left]

variable [MonoidalCategory C] [Abelian M] [Abelian D] (k : Type*) [Field k]
    [Linear k M] [Linear k D] [LinearModuleCategory D M k]
    (F : C ⥤ D) [F.Monoidal] (M)

/-- The surjective-to-injective direction of Theorem 7.17.4. No simplicity
or finiteness of the acting categories is needed for this direction. -/
theorem dualTensorFunctor_full_of_dominant (dom : IsDominant F) :
    (dualTensorFunctor k F M).Full := by
  let := RestrictAction.action F M
  constructor
  intro P Q a
  exact ⟨(ObjectProperty.homMk (show P.unmop.obj ⟶ Q.unmop.obj from
    ⟨a.unmop.hom.hom, RestrictAction.comm_of_dominant F dom
      (P := P.unmop.obj) (Q := Q.unmop.obj) a.unmop.hom.hom a.unmop.hom.comm⟩)).mop, rfl⟩

end CatLib
