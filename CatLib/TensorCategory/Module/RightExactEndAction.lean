/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:38:17 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RightExactMonoidal
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.TensorCategory.Module.ModuleFunctors
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Evaluation of tensor functors valued in linear endofunctors

The module associativity and unit maps for the evaluation action are the
inverses of the tensor and unit comparisons of the functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightExactLinearFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] endofunctorMonoidalCategory

variable (k : Type*) [Field k] {C E : Type*} [Category* C] [Category* E]
    [Abelian C] [Linear k C] [MonoidalCategory E]

/-- Endofunctors with composition ordered as in a left action. -/
abbrev reversedEnd (C : Type*) [Category* C] :=
  Monoidal.Transported (unmopEquiv (C ⥤ C))

/-- The inclusion remembers the underlying endofunctor. -/
abbrev inclusion : RightExactLinearFunctor k C C ⥤ reversedEnd C :=
  (rightExactLinear k C C).ι

instance : (inclusion k (C := C)).Monoidal := inclusionMonoidal k C

/-- The reversed endofunctor category gives left actions by evaluation. -/
def toEndMop : RightExactLinearFunctor k C C ⥤ (C ⥤ C)ᴹᵒᵖ :=
  inclusion k ⋙ (Monoidal.equivalenceTransported (unmopEquiv (C ⥤ C))).inverse

instance : (toEndMop k (C := C)).Monoidal := by
  unfold toEndMop
  infer_instance

private theorem toEndMop_μ (X Y : RightExactLinearFunctor k C C) :
    (μ (toEndMop k) X Y).unmop = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 (X.obj.obj (Y.obj.obj M))
  simp

private theorem toEndMop_η : (η (toEndMop k (C := C))).unmop = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 M
  simp

variable (G : E ⥤ RightExactLinearFunctor k C C) [G.Monoidal]

/-- Evaluate a monoidal family of right exact endofunctors. -/
@[instance_reducible] def action : MonoidalLeftAction E C :=
  actionOfMonoidalFunctorToEndofunctorMop (G ⋙ toEndMop k)

theorem actionAssoc_inv (X Y : E) (M : C) :
    letI := action k G
    (αₗ X Y M).inv = (μ G X Y).hom.app M := by
  let := action k G
  change (μ (G ⋙ toEndMop k) X Y).unmop.app M = _
  rw [comp_μ, unmop_comp, toEndMop_μ]
  exact Category.id_comp _

theorem actionAssoc_hom (X Y : E) (M : C) :
    letI := action k G
    (αₗ X Y M).hom = (δ G X Y).hom.app M := by
  let := action k G
  apply (cancel_epi (αₗ X Y M).inv).mp
  rw [Iso.inv_hom_id, actionAssoc_inv k G]
  exact (congrArg (fun t => t.hom.app M) (Functor.Monoidal.μ_δ G X Y)).symm

theorem actionUnit_hom (M : C) :
    letI := action k G
    (λₗ[E] M).hom = (η G).hom.app M := by
  let := action k G
  change (η (G ⋙ toEndMop k)).unmop.app M = _
  rw [comp_η, unmop_comp, toEndMop_η, Category.comp_id]
  rfl

variable [Abelian E] [Linear k E] [LocallyFinite k C] [G.Additive] [G.Linear k]

/-- Over a semisimple acting category, evaluation is exact in the acting
variable since all its short exact sequences split. -/
theorem linearModule_of_projective [∀ X : E, Projective X] :
    letI := action k G
    LinearModuleCategory E C k := by
  let := action k G
  have additive (M : C) : (actionRight E M).Additive :=
    inferInstanceAs ((G ⋙ (rightExactLinear k C C).ι) ⋙ (evaluation C C).obj M).Additive
  refine { additive_left := fun X => rightExactFunctor_le_additiveFunctor C C _ (G.obj X).property.1,
           linear_left := fun X => (G.obj X).property.2,
           linear_right := fun M => ?_,
           leftExact_right := fun M => (exact_of_all_projective (actionRight E M)).1,
           rightExact_right := fun M => (exact_of_all_projective (actionRight E M)).2 }
  constructor
  intro X Y f r
  exact congrArg (fun t => t.hom.app M) (G.map_smul r f)

end CatLib.RightExactLinearFunctor
