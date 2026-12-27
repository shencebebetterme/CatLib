/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:25:41 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndProduct
public import CatLib.TensorCategory.Module.FiniteBimoduleIntertwiner

/-! # Exterior action in functional composition order


The relative centers use functional composition. Simultaneously reversing
the two factors and the target transports the diagrammatic tensor product
to this convention, keeping the formulas on pure tensors unchanged.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
set_option backward.isDefEq.respectTransparency false
open CategoryTheory MonoidalCategory MonoidalOpposite

section
variable (A B : Type*) [Category* A] [Category* B]

/-- Reversing both tensor orders commutes with taking a product. -/
def reverseProd : Aᴹᵒᵖ × Bᴹᵒᵖ ⥤ (A × B)ᴹᵒᵖ :=
  (unmopFunctor A).prod (unmopFunctor B) ⋙ mopFunctor _

instance [MonoidalCategory A] [MonoidalCategory B] : (reverseProd A B).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  all_goals
    intros
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight]
    rfl

end
end CatLib

namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction endofunctorMonoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
local notation "U" => (mopFunctor M.endCat ⋙ M.toRightExact).prod (mopFunctor N.endCat ⋙ N.toRightExact)
local notation "K" => (U) ⋙ endProduct T

/-- Exterior tensor in the relative-center realization of bimodule endofunctors. -/
def endTensor : M.endCat × N.endCat ⥤ P.endCat where
  obj F := P.liftBimodule ((K).obj F).obj ((K).obj F).property
  map f := P.liftBimoduleMap ((K).map f).hom
  map_id F := P.endEmbedding.map_injective (by
    rw [CategoryTheory.Functor.map_id P.endEmbedding]
    exact congrArg (fun a => a.hom.mop) ((K).map_id F))
  map_comp f g := P.endEmbedding.map_injective (by
    rw [CategoryTheory.Functor.map_comp P.endEmbedding]
    exact congrArg (fun a => a.hom.mop) ((K).map_comp f g))

local notation "J" => endProduct T
open Functor.LaxMonoidal

/-- Underlying bimodule transformations detect equality. -/
theorem end_ext {X Y : P.endCat} {f g : X ⟶ Y}
    (h : (P.endEmbedding.map f).unmop = (P.endEmbedding.map g).unmop) : f = g :=
  P.endEmbedding.map_injective (Quiver.Hom.unmop_inj h)

/-- Comparison with the right exact functors in functional composition order. -/
def functional (M : FiniteBimoduleCategory.{u,v} k C D) :
    M.endCat ⥤ (RightExactBimoduleFunctor k C D M.carrier M.carrier)ᴹᵒᵖ :=
  (mopMopEquivalence M.endCat).inverse ⋙ reversedFunctor M.toRightExact

instance : M.functional.Monoidal := by unfold functional; infer_instance

instance : M.functional.IsEquivalence := by
  let : (reversedFunctor M.toRightExact).IsEquivalence :=
    inferInstanceAs (reversedEquivalence M.toRightExact.asEquivalence).functor.IsEquivalence
  unfold functional
  infer_instance

local notation "R" => M.functional.prod N.functional ⋙ reverseProd _ _ ⋙ reversedFunctor (J)

/-- The relative-center product induces the bimodule endofunctor product. -/
def endTensorComparison : endTensor T ⋙ P.functional ≅ R := Iso.refl _

instance : (endTensor T).Monoidal :=
  (exists_monoidal_lift _ _ (endTensorComparison T)).choose

instance : (endTensorComparison T).hom.IsMonoidal :=
  (exists_monoidal_lift _ _ (endTensorComparison T)).choose_spec

end CatLib.FiniteBimoduleCategory
