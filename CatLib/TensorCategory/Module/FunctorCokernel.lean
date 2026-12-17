/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:58:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctorLinear
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Detecting cokernels of module functors by evaluation

The pointwise descents are natural by uniqueness. They respect the
lineators because acting on the quotient map gives an epimorphism,
as seen by conjugating with the lineators at the source and target.
This only detects a given cokernel and does not require the entire module
functor category to have cokernels.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightExactModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]

variable (k C N) in
/-- Evaluation on right-exact linear module functors. -/
def evaluation (m : M) : RightExactModuleFunctor C M N k ⥤ N :=
  (rightExactModuleFunctor C M N k).ι ⋙ ModuleFunctor.forget ⋙
    (CategoryTheory.evaluation M N).obj m

variable [∀ X : C, (actionLeft N X).Additive]

instance evaluation_additive (m : M) : (evaluation k C N m).Additive where
  map_add := by intros; rfl

instance evaluation_linear [∀ X : C, (actionLeft N X).Linear k] (m : M) :
    (evaluation k C N m).Linear k where
  map_smul _ _ := rfl

variable {X Y Z : RightExactModuleFunctor C M N k} {f : X ⟶ Y} {g : Y ⟶ Z}

omit [∀ X : C, (actionLeft N X).Additive] in
/-- Pointwise epimorphisms are epimorphisms among module transformations. -/
theorem epiOfPointwise (g : Y ⟶ Z) (h : ∀ m : M, Epi ((evaluation k C N m).map g)) : Epi g where
  left_cancellation {W} a b w := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let := h m
    apply (cancel_epi ((evaluation k C N m).map g)).mp
    exact congrArg (fun t : Y ⟶ W => t.hom.hom.app m) w

/-- Evaluation at all objects jointly reflects a cokernel of module functors.
The result applies also when the acting and acted-on categories have
different Hom universes. -/
def isColimitOfPointwise (w : f ≫ g = 0)
    (hp : ∀ m : M, IsColimit ((CokernelCofork.ofπ g w).map (evaluation k C N m))) :
    IsColimit (CokernelCofork.ofπ g w) := by
  have he (m : M) : Epi (g.hom.hom.app m) := epi_of_isColimit_cofork (hp m)
  let : Epi g := epiOfPointwise g he
  refine CokernelCofork.IsColimit.ofπ' g w fun {W} t ht => ?_
  let d (m : M) := CokernelCofork.IsColimit.desc' (hp m) ((evaluation k C N m).map t)
    (by rw [← Functor.map_comp, ht, Functor.map_zero])
  have hd (m : M) : g.hom.hom.app m ≫ (d m).val = t.hom.hom.app m := (d m).property
  let a : Z.obj.toFunctor ⟶ W.obj.toFunctor := {
    app m := (d m).val
    naturality m n u := by
      apply (cancel_epi (g.hom.hom.app m)).mp
      rw [← Category.assoc, ← g.hom.hom.naturality, Category.assoc, hd,
        ← Category.assoc, hd, t.hom.hom.naturality] }
  have comm : IsModuleNatTrans C a := by
    intro c m
    have epi : Epi (c ⊴ₗ g.hom.hom.app m) := by
      have e : c ⊴ₗ g.hom.hom.app m =
          μₗ Y.obj.toFunctor c m ≫ g.hom.hom.app (c ⊙ₗ m) ≫
            δₗ Z.obj.toFunctor c m := by
        rw [← Category.assoc, g.hom.comm, Category.assoc, μₗ_comp_δₗ, Category.comp_id]
      rw [e]
      infer_instance
    apply (cancel_epi (c ⊴ₗ g.hom.hom.app m)).mp
    have fac (n : M) : g.hom.hom.app n ≫ a.app n = t.hom.hom.app n := hd n
    rw [← Category.assoc, ← g.hom.comm, Category.assoc, fac,
      ← actionHomRight_comp_assoc, fac, t.hom.comm]
  refine ⟨ObjectProperty.homMk (show Z.obj ⟶ W.obj from ⟨a, comm⟩), ?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  exact NatTrans.ext (funext hd)

end CatLib.RightExactModuleFunctor
