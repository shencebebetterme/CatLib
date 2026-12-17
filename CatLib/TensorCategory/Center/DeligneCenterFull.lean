/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:35:19 +08:00
-/
module

public import CatLib.TensorCategory.Center.DeligneCenterHom
public import CatLib.TensorCategory.DeligneRigid
public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness

/-! # Full faithfulness of the comparison on centers (EGNO 8.6.3)

Every object admits an epimorphism from an exterior product, and by duality
a monomorphism to one. This lets us test a functor on exterior Hom spaces
using kernels and cokernels in the source. Neither category needs to be
semisimple.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod TensorProduct
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

universe l v
variable {k : Type l} [Field k]
    {C D P : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} P]
    [MultitensorCategory k P]
section General
variable [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [Abelian D] [Linear k D] [MonoidalCategory D] [RigidCategory D]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D P) [T.tensor.obj.Monoidal]
local notation "J" => T.tensor.obj

/-- Dualizing an exterior presentation gives an embedding in an exterior
product. This works for any strong monoidal presentation. -/
theorem exists_mono_leftDual_to_exterior (Y : P) :
    ∃ (y : C × D) (i : (ᘁY : P) ⟶ (J).obj y), Mono i := by
  obtain ⟨x, p, hp⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) Y)
  have he : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have : Mono (ᘁp) := (leftDual_shortExact k _ he).mono_f
  let y : C × D := (ᘁx.1, ᘁx.2)
  let := pairExactPairing y x
  let b := leftDualIso (HasLeftDual.exact (Y := (J).obj x)) (mapExactPairing (J) y x)
  exact ⟨y, (ᘁp) ≫ b.hom, inferInstance⟩

theorem exists_mono_to_exterior (Y : P) :
    ∃ (y : C × D) (i : Y ⟶ (J).obj y), Mono i := by
  obtain ⟨y, i, hi⟩ := T.exists_mono_leftDual_to_exterior (Yᘁ)
  let a := leftDualIso (HasRightDual.exact (X := Y)) (LeftRigidCategory.leftDual (Yᘁ)).exact
  exact ⟨y, a.hom ≫ i, inferInstance⟩

/-- An exact faithful functor which is full on exterior Hom spaces is full
on the entire category. -/
theorem full_of_exterior {A : Type*} [Category* A] [Abelian A] (F : P ⥤ A)
    [F.Additive] [F.Faithful] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    (h : ∀ x y : C × D, Function.Surjective (F.map (X := (J).obj x) (Y := (J).obj y))) :
    F.Full where
  map_surjective {X Y} f := by
    obtain ⟨x, p, hp⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) X)
    obtain ⟨y, i, hi⟩ := T.exists_mono_to_exterior Y
    obtain ⟨g, hg⟩ := h x y (F.map p ≫ f ≫ F.map i)
    have hk : kernel.ι p ≫ g = 0 := by
      apply F.map_injective
      rw [F.map_comp, hg, ← F.map_comp_assoc, kernel.condition, F.map_zero, zero_comp, F.map_zero]
    let a := Abelian.epiDesc p g hk
    have ha : F.map a = f ≫ F.map i := by
      apply (cancel_epi (F.map p)).mp
      rw [← F.map_comp, Abelian.comp_epiDesc, hg]
    have hc : a ≫ cokernel.π i = 0 := by
      apply F.map_injective
      rw [F.map_comp, ha, Category.assoc, ← F.map_comp, cokernel.condition, F.map_zero, comp_zero, F.map_zero]
    refine ⟨Abelian.monoLift i a hc, (cancel_mono (F.map i)).mp ?_⟩
    rw [← F.map_comp, Abelian.monoLift_comp, ha]

end General

section Centers

variable [MultitensorCategory k C] [MultitensorCategory k D]
    {E : Type (max (v+1) l)} [Category.{v} E] [MultitensorCategory k E]
    (R : DeligneTensorProduct.{v,max (v+1) l} k C D E) [R.tensor.obj.Monoidal]
    (S : DeligneTensorProduct.{v,max (v+1) l} k (Center C) (Center D) P)

local notation "L" => R.centerComparison S
local notation "e" => R.centerComparisonIso S

/-- On exterior Hom tensors the comparison is intertwined by its defining
natural isomorphism. -/
theorem centerComparison_mapTensor (X Y : Center C) (Z W : Center D)
    (t : (X ⟶ Y) ⊗[k] (Z ⟶ W)) :
    (L).map (S.tensor.mapTensor X Y Z W t) ≫ (e).hom.app (Y,W) =
      (e).hom.app (X,Z) ≫ R.centerExteriorBilinear.mapTensor X Y Z W t := by
  induction t with
  | tmul a b =>
    rw [RightExactBilinearFunctor.mapTensor_tmul, RightExactBilinearFunctor.mapTensor_tmul]
    exact (e).hom.naturality (a ×ₘ b)
  | add a b ha hb =>
    rw [map_add, Functor.map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]

/-- Fullness on exterior objects follows from the tensor formula for central maps. -/
theorem centerComparison_full_exterior (x y : Center C × Center D) :
    Function.Surjective ((L).map (X := S.tensor.obj.obj x) (Y := S.tensor.obj.obj y)) := by
  intro f
  obtain ⟨t, ht⟩ := (R.centerExterior_mapTensor_bijective x.1 y.1 x.2 y.2).surjective
    ((e).inv.app x ≫ f ≫ (e).hom.app y)
  refine ⟨S.tensor.mapTensor _ _ _ _ t, (cancel_mono ((e).hom.app y)).mp ?_⟩
  rw [centerComparison_mapTensor, ht]
  simp

variable [S.tensor.obj.Monoidal] [RingCategory k E] [RingCategory k P]

/-- The strong monoidal functor from the product of centers to the center of
the product is full and faithful. -/
def centerComparisonFullyFaithful : (L).FullyFaithful := by
  have hF := R.centerComparison_isTensorFunctor S
  have : (L).Faithful := hF.toFaithful
  have : (L).PreservesMonomorphisms := preservesMonomorphisms_of_rightExactMonoidal k _
  have : (L).Full := S.full_of_exterior (L) (R.centerComparison_full_exterior S)
  exact Functor.FullyFaithful.ofFullyFaithful _

end Centers
end CatLib.DeligneTensorProduct
