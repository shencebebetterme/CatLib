/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:11:08 +08:00
-/
import CatLib.CategoryTheory.Monoidal.ReassociationUnit

/-! # Recovering the original unitors

Forget the unit constraints of an arbitrary monoidal category and keep
`u = λ_ (𝟙_ C)`. Both reconstructed unitors must agree with the originals.
-/

noncomputable section
namespace Test.ReassociationUnit
open CategoryTheory MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C]

private def data : TensorReassociation C where
  tensor X Y := X ⊗ Y
  map f g := f ⊗ₘ g
  map_id := id_tensorHom_id
  map_comp := tensorHom_comp_tensorHom
  α X Y Z := (α_ X Y Z).hom
  naturality := associator_naturality

private theorem iso (X Y Z : C) : IsIso ((data C).α X Y Z) := (α_ X Y Z).isIso_hom

private theorem coherent (Z : C) : (data C).PentagonAt Z := by
  intro W X Y
  simpa only [data, TensorReassociation.right, TensorReassociation.left, tensorHom_id, id_tensorHom]
    using pentagon W X Y Z

private def left : ((data C).tensorLeft (𝟙_ C)).FullyFaithful :=
  (Functor.FullyFaithful.id C).ofIso (NatIso.ofComponents (fun X => (λ_ X).symm) (by
    intro X Y f
    change f ≫ (λ_ Y).inv = (λ_ X).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f)
    simp))

private def right : ((data C).tensorRight (𝟙_ C)).FullyFaithful :=
  (Functor.FullyFaithful.id C).ofIso (NatIso.ofComponents (fun X => (ρ_ X).symm) (by
    intro X Y f
    change f ≫ (ρ_ Y).inv = (ρ_ X).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ C))
    simp))

@[instance_reducible] private def rebuilt : MonoidalCategory C :=
  (data C).monoidalOfUnit (iso C) (coherent C) (λ_ (𝟙_ C)) (left C) (right C)

example (X : C) : (rebuilt C).leftUnitor X = λ_ X := by
  apply Iso.ext
  apply (left C).map_injective
  apply (cancel_epi (α_ (𝟙_ C) (𝟙_ C) X).hom).mp
  refine ((data C).unitLeft_eq (iso C) (λ_ (𝟙_ C)) (left C) X).trans ?_
  change (λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 X = _ ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ X).hom)
  rw [unitors_equal, id_tensorHom, tensorHom_id, triangle]

example (X : C) : (rebuilt C).rightUnitor X = ρ_ X := by
  apply Iso.ext
  apply (right C).map_injective
  refine ((data C).unitRight_eq (iso C) (λ_ (𝟙_ C)) (right C) X).trans ?_
  change (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙 X ⊗ₘ (λ_ (𝟙_ C)).hom) = (ρ_ X).hom ⊗ₘ 𝟙 (𝟙_ C)
  rw [id_tensorHom, tensorHom_id, triangle]

#print axioms CatLib.TensorReassociation.monoidalOfUnit
#print axioms CatLib.TensorReassociation.unit_associative
#print axioms CatLib.TensorReassociation.unit_associative_of_functor

end Test.ReassociationUnit
