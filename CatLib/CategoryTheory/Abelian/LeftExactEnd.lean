/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:19:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OppositeLinear
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Left exact linear endofunctors (EGNO §7.3)

The tensor in `Endₗ(M)` applies the right factor first. It is the restriction
of the monoidal opposite of Mathlib's endofunctor category. Finite limits
are computed pointwise. This does not assert that cokernels are pointwise.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (M : Type*) [Category* M] [Abelian M] [Linear k M]

/-- The defining conditions for an object of `Endₗ(M)` in the linear setting. -/
def leftExactEnd : ObjectProperty (M ⥤ M)ᴹᵒᵖ :=
  fun F => leftExactFunctor M M F.unmop ∧ F.unmop.Linear k

/-- EGNO's category of left exact linear endofunctors, with all natural transformations. -/
abbrev LeftExactEnd := (leftExactEnd k M).FullSubcategory

namespace LeftExactEnd

instance isMonoidal : (leftExactEnd k M).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (PreservesFiniteLimits (𝟭 M)), inferInstanceAs ((𝟭 M).Linear k)⟩
  prop_tensor F G hF hG := by
    let : PreservesFiniteLimits F.unmop := hF.1
    let : PreservesFiniteLimits G.unmop := hG.1
    let : F.unmop.Linear k := hF.2
    let : G.unmop.Linear k := hG.2
    exact ⟨inferInstanceAs (PreservesFiniteLimits (G.unmop ⋙ F.unmop)),
      inferInstanceAs ((G.unmop ⋙ F.unmop).Linear k)⟩

/-- The ambient endofunctor tensor is local, so expose the restricted one explicitly. -/
instance monoidalCategory : MonoidalCategory (LeftExactEnd k M) :=
  ObjectProperty.fullMonoidalSubcategory (leftExactEnd k M)

/-- The underlying ordinary endofunctor. -/
abbrev forget : LeftExactEnd k M ⥤ M ⥤ M :=
  (leftExactEnd k M).ι ⋙ (unmopEquiv (M ⥤ M)).functor

@[simp] theorem tensor_obj (F G : LeftExactEnd k M) :
    (F ⊗ G).obj.unmop = G.obj.unmop ⋙ F.obj.unmop := rfl

@[simp] theorem unit_obj : (𝟙_ (LeftExactEnd k M)).obj.unmop = 𝟭 M := rfl

/-- The limit of a diagram of left exact functors is left exact because limits commute
with limits. Naturality of the projections gives linearity. -/
theorem limit_mem {J : Type} [SmallCategory J] [FinCategory J]
    (K : J ⥤ LeftExactEnd k M) :
    leftExactEnd k M (mop (limit (K ⋙ forget k M))) := by
  let E := K ⋙ forget k M
  have h (j : J) : PreservesFiniteLimits (E.obj j) := (K.obj j).property.1
  have : PreservesFiniteLimits E.flip := preservesFiniteLimits_of_evaluation _ h
  refine ⟨preservesFiniteLimits_of_natIso (limitIsoFlipCompLim E).symm, ?_⟩
  change (limit E).Linear k
  constructor
  intro X Y f r
  apply limit_obj_ext
  intro j
  have : (E.obj j).Linear k := (K.obj j).property.2
  rw [(limit.π E j).naturality, Linear.smul_comp, (limit.π E j).naturality,
    Functor.map_smul, Linear.comp_smul]

/-- The underlying endofunctor inclusion creates finite limits. -/
instance forget_createsLimitsOfShape {J : Type} [SmallCategory J] [FinCategory J] :
    CreatesLimitsOfShape J (forget k M) where
  CreatesLimit {K} := by
    let L : LeftExactEnd k M := ⟨mop (limit (K ⋙ forget k M)), limit_mem k M K⟩
    exact createsLimitOfFullyFaithfulOfIso L (Iso.refl _)

instance : HasFiniteLimits (LeftExactEnd k M) where
  out _ _ _ := ⟨fun K => hasLimit_of_created K (forget k M)⟩

instance forget_preservesFiniteLimits : PreservesFiniteLimits (forget k M) where
  preservesFiniteLimits _ _ _ := inferInstance

/-- Evaluation at a module object. -/
abbrev eval (m : M) := forget k M ⋙ (evaluation M M).obj m

instance eval_preservesFiniteLimits (m : M) : PreservesFiniteLimits (eval k M m) := by
  have : PreservesFiniteLimits ((evaluation M M).obj m) := ⟨fun _ _ _ => inferInstance⟩
  exact comp_preservesFiniteLimits _ _

end LeftExactEnd
end CatLib
