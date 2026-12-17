/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:37:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneImage
public import CatLib.CategoryTheory.Abelian.DeligneStages
public import CatLib.HopfAlgebra.ComoduleTensor.FiniteDeligne
public import CatLib.HopfAlgebra.ComoduleTensor.CorestrictionExterior

/-! # Deligne products on finite subcoalgebra stages

All three categories are covered by full images, with the same directed
index consisting of pairs of finite-dimensional subcoalgebras. Restrict
the exterior bifunctor and identify it with the corresponding finite
product by change of coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Limits FiniteSubcoalgebra
open scoped TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe v u
variable {k A B C D : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    [AddCommGroup D] [Module k D] [Coalgebra k D]

theorem corestrict_image_abelian (f : A →ₗc[k] B) (hf : Function.Injective f) :
    StageAbelian (corestrict f).essImage := by
  have := corestrict_full f hf
  exact StageAbelian.ofAbelian _ (DeligneImage.abelian (corestrict f)) rfl

theorem corestrict_image_preserves (f : A →ₗc[k] B) (hf : Function.Injective f) :
    PreservesFiniteColimits (corestrict f).essImage.ι := by
  have := corestrict_full f hf
  exact DeligneImage.preserves (corestrict f)

theorem tensor_image_mono {S S' : FiniteSubcoalgebra k A}
    {T T' : FiniteSubcoalgebra k B} (hs : S ≤ S') (ht : T ≤ T') :
    (corestrict (tensorSubtype S T)).essImage ≤
      (corestrict (tensorSubtype S' T')).essImage := by
  let f := Coalgebra.TensorProduct.map (inclusion hs) (inclusion ht)
  apply corestrict_essImage_le (f := f)
  intro x
  induction x with
  | tmul a b => rfl
  | add a b ha hb => simp [ha, hb]

/-- The product of two objects descending to the two subcoalgebras
descends to their tensor product. -/
theorem exterior_mem_essImage (f : A →ₗc[k] C) (g : B →ₗc[k] D)
    (X : FiniteRightComodule k C) (Y : FiniteRightComodule k D)
    (hx : (corestrict f).essImage X) (hy : (corestrict g).essImage Y) :
    (corestrict (Coalgebra.TensorProduct.map f g)).essImage (exterior X Y) := by
  obtain ⟨U,⟨i⟩⟩ := hx
  obtain ⟨V,⟨j⟩⟩ := hy
  exact ⟨exterior U V, ⟨(corestrictExteriorIso f g U V).symm ≪≫
    (exteriorFunctor k C D).mapIso (Iso.prod i j)⟩⟩

variable (k A B)

/-- Finite stages cover both factors and the whole tensor coalgebra. -/
def subcoalgebraStages : DeligneStages (exteriorBilinear k A B)
    (FiniteSubcoalgebra k A × FiniteSubcoalgebra k B) where
  left i := (corestrict i.1.subtype).essImage
  right i := (corestrict i.2.subtype).essImage
  prod i := (corestrict (tensorSubtype i.1 i.2)).essImage
  left_mono _ _ h := corestrict_essImage_le (f := inclusion h.1) (fun _ => rfl)
  right_mono _ _ h := corestrict_essImage_le (f := inclusion h.2) (fun _ => rfl)
  prod_mono _ _ h := tensor_image_mono h.1 h.2
  left_cover X := by
    obtain ⟨S,h⟩ := exists_finite_stage X
    exact ⟨(S,⊥),h⟩
  right_cover Y := by
    obtain ⟨T,h⟩ := exists_finite_stage Y
    exact ⟨(⊥,T),h⟩
  prod_cover Z := by
    obtain ⟨S,T,h⟩ := exists_finite_tensor_stage Z
    exact ⟨(S,T),h⟩
  left_abelian i := corestrict_image_abelian _ i.1.val.subtype_injective
  right_abelian i := corestrict_image_abelian _ i.2.val.subtype_injective
  prod_abelian i := corestrict_image_abelian _ (tensorSubtype_injective i.1 i.2)
  left_preserves i := corestrict_image_preserves _ i.1.val.subtype_injective
  right_preserves i := corestrict_image_preserves _ i.2.val.subtype_injective
  prod_preserves i := corestrict_image_preserves _ (tensorSubtype_injective i.1 i.2)
  closed i := exterior_mem_essImage i.1.subtype i.2.subtype

attribute [local instance] DeligneImage.abelian

set_option maxHeartbeats 800000 in
/-- The restricted exterior functor has the Deligne universal property. -/
theorem stage_universal (E : Type v) [Category.{u} E] [Abelian E] [Linear k E]
    (i : FiniteSubcoalgebra k A × FiniteSubcoalgebra k B) :
    (deligneRestriction k E ((subcoalgebraStages k A B).tensor i)).IsEquivalence := by
  let S := i.1
  let T := i.2
  have := corestrict_full S.subtype S.val.subtype_injective
  have := corestrict_full T.subtype T.val.subtype_injective
  have := corestrict_full (tensorSubtype S T) (tensorSubtype_injective S T)
  let L := DeligneImage.ofAmbientSquare (corestrict S.subtype) (corestrict T.subtype)
    (corestrict (tensorSubtype S T)) (finiteDeligne.{v,u} k S.val T.val)
    ((subcoalgebraStages k A B).tensor i) (corestrictExterior S.subtype T.subtype)
  exact L.universal E

end CatLib.FiniteRightComodule
