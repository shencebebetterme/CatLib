/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:56:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactPair
public import CatLib.TensorCategory.Module.RankOneYoneda
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Rank-one functors under change of acting category (EGNO 7.17.4)

The map `F([X,n]₍C₎) ⟶ [X,n]₍D₎` is adjoint to the evaluation on `n`.
Acting by this map on `Z` gives an equivariant transformation between the
two rank-one endofunctors. We obtain its lineator square by taking the
mate of the restricted adjunction unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal
open DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C D M : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [Category* M] [MonoidalLeftAction D M]

/-- The inverse action associator uses the tensorator of `F`. -/
theorem assoc_inv (A B : C) (m : M) :
    letI := action F M
    (αₗ A B m).inv = (αₗ (F.obj A) (F.obj B) m).inv ≫ μ F A B ⊵ₗ m := by
  let := action F M
  rfl

/-- Restrict an equivariant map `O_Z ⟶ O_X ⋙ T` between functors on the
regular module category. Its new component at `A` is the old one at `F(A)`. -/
def orbitMap {X Z : M} (T : ModuleFunctor D M M)
    (a : actionRightModuleFunctor Z ⟶ (actionRightModuleFunctor X).comp T) :
    letI := action F M
    (actionRightModuleFunctor Z : ModuleFunctor C C M) ⟶
      (actionRightModuleFunctor X).comp (restrict F T) := by
  letI := action F M
  refine ⟨{ app A := a.hom.app (F.obj A), naturality := fun _ _ f =>
    a.hom.naturality (F.map f) }, ?_⟩
  intro A B
  have ha := a.comm (F.obj A) (F.obj B)
  change (αₗ (F.obj A) (F.obj B) Z).inv ≫ a.hom.app (F.obj A ⊗ F.obj B) =
    F.obj A ⊴ₗ (a.hom.app (F.obj B)) ≫ μₗ T.toFunctor (F.obj A) (F.obj B ⊙ₗ X) ≫
      T.toFunctor.map (αₗ (F.obj A) (F.obj B) X).inv at ha
  change (αₗ A B Z).inv ≫ a.hom.app (F.obj (A ⊗ B)) =
    F.obj A ⊴ₗ (a.hom.app (F.obj B)) ≫ μₗ T.toFunctor (F.obj A) (F.obj B ⊙ₗ X) ≫
      T.toFunctor.map (αₗ A B X).inv
  have nat := a.hom.naturality (μ F A B)
  change μ F A B ⊵ₗ Z ≫ a.hom.app (F.obj (A ⊗ B)) =
    a.hom.app (F.obj A ⊗ F.obj B) ≫ T.toFunctor.map (μ F A B ⊵ₗ X) at nat
  rw [assoc_inv, assoc_inv, Category.assoc, nat, ← Category.assoc, ha, T.toFunctor.map_comp]
  simp only [Category.assoc]

section Comparison

variable {A B N : Type*} [Category* A] [Category* B] [Category* N]
    {L : A ⥤ B} {R : B ⥤ A} {O : B ⥤ N} {H : N ⥤ B} {K : N ⥤ A}

/-- Under a composite adjunction the comparison of the two right adjoints
is the first counit up to an isomorphism. -/
theorem mono_comparison (a : L ⊣ R) (b : O ⊣ H) (c : L ⋙ O ⊣ K) (n : N)
    [Mono (a.counit.app (H.obj n))] :
    Mono ((b.homEquiv (L.obj (K.obj n)) n) (c.counit.app n)) := by
  let i := c.rightAdjointUniq (a.comp b)
  have eq : (b.homEquiv (L.obj (K.obj n)) n) (c.counit.app n) =
      L.map (i.hom.app n) ≫ a.counit.app (H.obj n) := by
    apply (b.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, b.homEquiv_counit, O.map_comp, Category.assoc]
    simpa only [Functor.comp_map, Adjunction.comp_counit_app] using
      (c.rightAdjointUniq_hom_app_counit (a.comp b) n).symm
  rw [eq]
  infer_instance

end Comparison

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [Abelian D] [Linear k D]
    [Abelian M] [Linear k M] [LinearModuleCategory D M k]
    [F.Additive] [IsTensorFunctor k F]

/-- A monic counit embeds the restricted rank-one functor into the
restriction of its counterpart over the larger acting category. -/
theorem exists_mono_rankOne {R : D ⥤ C} (a : F ⊣ R) (mono : ∀ Y, Mono (a.counit.app Y))
    (X Z : M) {H : RightExactModuleFunctor D M D k}
    (d : AdjunctionData (orbitModuleFunctor (C := D) k X) H) :
    letI := action F M
    letI := linearOfTensorFunctor F M k
    ∀ {K : RightExactModuleFunctor C M C k},
      AdjunctionData (orbitModuleFunctor (C := C) k X) K →
      ∃ i : rankOne K Z ⟶ (dualTensorFunctor k F M).obj (rankOne H Z), Mono i := by
  let := action F M
  let := linearOfTensorFunctor F M k
  intro K c
  let T := rankOne H Z
  let U := (dualTensorFunctor k F M).obj T
  let b := (d.precomposeAdjunction M).unit.app (orbitModuleFunctor (C := D) k Z)
  let v : orbitModuleFunctor (C := C) k Z ⟶
      (precompose M (orbitModuleFunctor (C := C) k X)).obj U.unmop :=
    ObjectProperty.homMk (orbitMap F (X := X) (Z := Z) T.unmop.obj b.hom)
  let i : rankOne K Z ⟶ U := (rankOneMate c Z U).symm v
  have app (n : M) : i.unmop.hom.hom.app n =
      d.adj.homEquiv (F.obj (K.obj.toFunctor.obj n)) n (c.adj.counit.app n) ⊵ₗ Z := by
    change (𝟙 _ ≫ d.adj.unit.app (F.obj (K.obj.toFunctor.obj n)) ⊵ₗ Z ≫ 𝟙 _) ≫
        (𝟙 _ ≫ H.obj.toFunctor.map (c.adj.counit.app n) ⊵ₗ Z ≫ 𝟙 _) = _
    rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id,
      d.adj.homEquiv_unit]
    exact ((actionRight D Z).map_comp _ _).symm
  have mon (n : M) : Mono (i.unmop.hom.hom.app n) := by
    rw [app]
    let q : F ⋙ actionRight D X ⊣ K.obj.toFunctor := c.adj
    let r : actionRight D X ⊣ H.obj.toFunctor := d.adj
    let := mono_comparison a r q n
    exact inferInstanceAs (Mono ((actionRight D Z).map
      ((r.homEquiv (F.obj (K.obj.toFunctor.obj n)) n) (q.counit.app n))))
  refine ⟨i, ⟨?_⟩⟩
  intro W f g w
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext n
  apply (cancel_mono (i.unmop.hom.hom.app n)).mp
  exact congrArg (fun t : W ⟶ U => t.unmop.hom.hom.app n) w

end CatLib.RestrictAction
