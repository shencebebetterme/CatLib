/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:39:46 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockDimension
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import CatLib.TensorCategory.Module.DualLinearAction
public import CatLib.TensorCategory.Module.MoritaEquivalence
public import CatLib.FusionCategory.SemisimpleDual

/-! # Module functors out of a multifusion column

Evaluation at the unit summand embeds the category of module functors from
the corresponding column fully faithfully and exactly into the target.
In particular semisimplicity of the target implies semisimplicity of this
functor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {U : C} (u : Retract U (𝟙_ C))
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

/-- Equivariant transformations on a column are determined by an arbitrary
map between the values at its unit summand. -/
def columnEvaluationFullyFaithful :
    (evaluation k C M (columnUnit k u)).FullyFaithful := by
  let P := project k u
  let r := precomposeFullyFaithful M P (projectAdjunction k u)
  let := r.faithful
  let := r.full
  let W := precompose M P ⋙ (regularEquivalence k C M).functor
  let E := evaluation k C M (columnUnit k u)
  let t : W ≅ E := NatIso.ofComponents
    (fun H => H.obj.toFunctor.mapIso (λₗ[C] (columnUnit k u))) (by
      intro H I a
      exact (a.hom.hom.naturality (λₗ[C] (columnUnit k u)).hom).symm)
  let : E.Full := Functor.Full.of_iso t
  let : E.Faithful := Functor.Faithful.of_iso t
  exact Functor.FullyFaithful.ofFullyFaithful E

variable [FiniteAbelianCategory k M]

theorem columnFunctors_semisimple (ss : ∀ m : M, IsFiniteSemisimple m) :
    letI := columnLinear k u
    letI := columnFinite k u
    letI := RightExactModuleFunctor.abelian k C (Column u) M
    ∀ F : RightExactModuleFunctor C (Column u) M k, IsFiniteSemisimple F := by
  let := columnLinear k u
  let := columnFinite k u
  let := RightExactModuleFunctor.abelian k C (Column u) M
  let := RightExactModuleFunctor.finiteAbelian k C (Column u) M
  let E := evaluation k C M (columnUnit k u)
  let ff := columnEvaluationFullyFaithful k u M
  let := ff.full
  let := ff.faithful
  let ⟨_,_⟩ := evaluation_exact k M (columnExact k u) (columnUnit k u)
  let : E.ReflectsIsomorphisms := ff.reflectsIsomorphisms
  let := E.balanced_of_preserves
  intro F
  apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) F)
  intro S hs _
  let := E.projective_of_map_projective (projective_of_semisimple ss (E.obj S.X₃))
  exact ⟨hs.splittingOfProjective⟩

end CatLib.BlockMorita
