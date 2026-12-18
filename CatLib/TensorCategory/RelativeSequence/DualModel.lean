/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:25:17 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualEmbedding
public import CatLib.TensorCategory.Center.Dimension

/-! # Tensor models of the dual category and evaluation -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open DualModuleCategory MonoidalOpposite

universe l v
variable {k : Type l} [Field k] {C L D : Type*}
    [Category.{v} C] [Category.{v} L] [Category.{v} D]
    [FiniteTensorCategory k C] [Abelian L] [Linear k L] [MonoidalLeftAction C L]
    [LinearModuleCategory C L k] [FiniteTensorCategory k D]

/-- A linear tensor equivalence with the dual category. Allows a smaller
model for the module endofunctors in Deligne products. -/
structure DualModel (k : Type l) [Field k] (C L D : Type*)
    [Category.{v} C] [Category.{v} L] [Category.{v} D]
    [FiniteTensorCategory k C] [Abelian L] [Linear k L] [MonoidalLeftAction C L]
    [LinearModuleCategory C L k] [FiniteTensorCategory k D] where
  equiv : D ≌ DualModuleCategory C L k
  monoidal : equiv.functor.Monoidal
  additive : equiv.functor.Additive
  linear : equiv.functor.Linear k

namespace DualModel

variable (d : DualModel k C L D)

include d in
theorem dimension [IsAlgClosed k] [FiniteAbelianCategory k L]
    (tr : TransitiveAction C L) (nz : ∃ x : L, ¬ IsZero x) :
    globalFPDim k D = globalFPDim k C := by
  obtain ⟨x,hx⟩ := nz
  obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) x).exists_epi_simple hx
  let : Nonempty (SimpleClass L) := ⟨s⟩
  have ex := ModuleWeight.exact k tr
  have ind := tr.indecomposable k
  let := finiteTensorOfIndecomposable k ex ind
  let := d.monoidal
  let := d.additive
  let := d.linear
  exact (globalFPDim_equivalence k d.equiv).trans (globalFPDim_of_exact k ex ind).symm

variable [MonoidalLeftAction D L]

/-- Under the evaluation action every nonzero object generates.
The rank-one functor [x,−] ⊙ y sends x to an object containing y. -/
theorem transitive (ex : IsExactModuleAction C L)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (d.equiv.functor.obj X).unmop.obj.toFunctor.obj x)) :
    TransitiveAction D L := by
  intro x hx y
  let a := orbitRightAdjointData k ex x
  let t := orbitRightInternalHom a.2 x
  let r := (t.homEquiv).symm (λₗ[C] x).hom
  have ne : r ≠ 0 := by
    intro z
    have h := t.homEquiv_eq r
    rw [show t.homEquiv r = (λₗ[C] x).hom from Equiv.apply_symm_apply _ _,z] at h
    change (λₗ[C] x).hom = (actionRight C x).map (0 : 𝟙_ C ⟶ _) ≫ _ at h
    let : (actionRight C x).Additive := Functor.additive_of_preserves_binary_products _
    rw [Functor.map_zero,zero_comp] at h
    exact hx ((IsZero.iff_id_eq_zero _).mpr ((λₗ[C] x).inv_hom_id.symm.trans
      (by rw [h,comp_zero])))
  let := RingCategory.simpleUnit (C := C) k
  let := mono_of_nonzero_from_simple ne
  let G := rankOne a.1 y
  let X := d.equiv.inverse.obj G
  let u := (ev X x).some ≪≫ ((unmopFunctor _ ⋙ (rightExactModuleFunctor C L L k).ι ⋙
    ModuleFunctor.forget ⋙ (evaluation L L).obj x).mapIso (d.equiv.counitIso.app G))
  exact ⟨X,_,(actionRight C y).map r ≫ u.inv,(λₗ[C] y).hom,by infer_instance,inferInstance⟩

end DualModel
end RelativeSequence
end CatLib
