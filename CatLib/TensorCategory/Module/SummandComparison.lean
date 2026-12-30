/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:39:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.BiproductNaturality
public import CatLib.TensorCategory.Module.InternalProduct
public import CatLib.TensorCategory.Module.Postcomposition

/-! # Comparing individual summands with the external product

For an internal direct sum, the inverse to assembly sends each
summand to tuples concentrated at its own coordinate. At that coordinate
the original object is recovered by an equivariant natural isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {I M : Type*} [Category* M]

/-- When every other entry is zero, an injection into a biproduct is invertible. -/
theorem isIso_biproduct_ι_of_isZero [HasZeroMorphisms M] (m : I → M)
    [HasBiproduct m] (i : I) (h : ∀ j, i ≠ j → IsZero (m j)) :
    IsIso (biproduct.ι m i) := by
  refine ⟨⟨biproduct.π m i, by simp, ?_⟩⟩
  apply biproduct.hom_ext'
  intro j
  by_cases he : i = j
  · subst j
    simp
  · exact (h j he).eq_of_src _ _

namespace IsInternalModuleDirectSum
open ModuleFunctor
variable [Finite I] [Abelian M] {C : Type*} [Category* C]
    [MonoidalCategory C] [LeftRigidCategory C] [MonoidalLeftAction C M]
    {S : I → ObjectProperty M} (d : IsInternalModuleDirectSum C S)
local notation "D" => (fun i => ObjectProperty.FullSubcategory (S i))
local notation "inc" => (fun i => fullSubcategoryModuleInclusion _ (d.stable i))

/-- The inclusion of a coordinate into assembly is equivariant. -/
def injection (i : I) :
    letI := fun j => fullSubcategoryAction _ (d.stable j)
    (eval C D i).comp (inc i) ⟶ d.equivalence.toModuleFunctor := by
  letI := fun j => fullSubcategoryAction _ (d.stable j)
  exact (evalPi inc i).hom ≫ whiskerLeft (pi inc) (biproductι C M i)

/-- On a family concentrated at one coordinate, assembly is that coordinate's inclusion. -/
def summandIso {L : Type*} [Category* L] [MonoidalLeftAction C L] (i : I)
    (K : letI := fun j => fullSubcategoryAction _ (d.stable j)
         ModuleFunctor C L (∀ j, (S j).FullSubcategory))
    (h : letI := fun j => fullSubcategoryAction _ (d.stable j)
         ∀ l j, i ≠ j → IsZero ((K.toFunctor.obj l) j).obj) :
    letI := fun j => fullSubcategoryAction _ (d.stable j)
    (K.comp (eval C D i)).comp (inc i) ≅ K.comp d.equivalence.toModuleFunctor := by
  letI := fun j => fullSubcategoryAction _ (d.stable j)
  let a := whiskerLeft K (d.injection i)
  letI (l : L) : IsIso (a.hom.app l) := by
    let m := fun j => ((K.toFunctor.obj l) j).obj
    change IsIso (𝟙 _ ≫ biproduct.ι m i)
    rw [Category.id_comp]
    exact isIso_biproduct_ι_of_isZero m i (h l)
  letI := NatIso.isIso_of_isIso_app a.hom
  exact compAssoc K (eval C D i) (inc i) ≪≫
    isoMk (asIso a.hom) a.comm (IsModuleNatTrans.inv (asIso a.hom) a.comm)

/-- Splitting an object of a single component produces zero elsewhere. -/
theorem split_other {i j : I} (h : i ≠ j) {x : M} (hx : S i x) :
    letI := fun l => fullSubcategoryAction _ (d.stable l)
    IsZero ((d.equivalence.inverse.toFunctor.obj x) j).obj := by
  let := fun l => fullSubcategoryAction _ (d.stable l)
  let m := d.equivalence.inverse.toFunctor.obj x
  let v := fun l => (m l).obj
  let e : ⨁ v ≅ x := d.equivalence.toFunctor.asEquivalence.counitIso.app x
  have a := d.orthogonal h.symm (m j).property hx (biproduct.ι v j ≫ e.hom)
  apply (IsZero.iff_id_eq_zero (v j)).mpr
  have z : biproduct.ι v j = 0 := (cancel_mono e.hom).mp (by simpa using a)
  rw [← biproduct.ι_π_self v j, z, zero_comp]

/-- Splitting a component and evaluating at its own index recovers the identity. -/
def split_same (i : I) :
    letI := fun j => fullSubcategoryAction _ (d.stable j)
    ((inc i).comp d.equivalence.inverse.toModuleFunctor).comp (eval C D i) ≅
      id C (S i).FullSubcategory := by
  letI := fun j => fullSubcategoryAction _ (d.stable j)
  let K := (inc i).comp d.equivalence.inverse.toModuleFunctor
  letI : (inc i).toFunctor.Faithful := inferInstanceAs (S i).ι.Faithful
  letI : (inc i).toFunctor.Full := inferInstanceAs (S i).ι.Full
  apply (postcomposeFullyFaithful (M := (S i).FullSubcategory) (inc i)).preimageIso
  exact d.summandIso i K (fun l _ h => d.split_other h l.property) ≪≫
    cancelTarget _ _ d.equivalence.counitIso (inc i) ≪≫ (idComp (inc i)).symm

end IsInternalModuleDirectSum
end CatLib
