/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:48:24 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.SemisimpleSubcategory
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint

/-! # The maximal quotient in the common tensor subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A D : Type*}
    [Category.{v} A] [Category.{v} D] [FiniteTensorCategory k A] [FiniteTensorCategory k D]
    (u : D ⥤ A) [u.Additive] [u.Monoidal] [IsTensorFunctor k u] [u.Full]
    {L : A ⥤ D} (a : L ⊣ u)


include k a
/-- The left adjoint to a tensor embedding takes the maximal quotient
lying in the subcategory. -/
theorem quotient_epi (X : A) : Epi (a.unit.app X) := by
  apply Abelian.epi_of_cokernel_π_eq_zero
  obtain ⟨Y,⟨e⟩⟩ := IsTensorFunctor.essImage_of_epi k u (cokernel.π (a.unit.app X))
  apply (cancel_mono e.inv).mp
  obtain ⟨f,hf⟩ := u.map_surjective (cokernel.π (a.unit.app X) ≫ e.inv)
  have z : f = 0 := by
    apply (a.homEquiv X Y).injective
    rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,hf,← Category.assoc,
      cokernel.condition,zero_comp,u.map_zero,comp_zero]
  rw [← hf,z,u.map_zero,zero_comp]

local notation "P" => SimpleProjectiveCovers.choose k A

omit [u.Full] in
/-- The dimension of the image of the regular projective under the
left adjoint is the global dimension of the subcategory. -/
theorem quotient_regular [Fintype (SimpleClass A)] :
    (∑ x : SimpleClass A, fpDim k (L.obj ((P).obj x)) * fpDim k x.rep) =
      globalFPDim k D := by
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite (SimpleClass D)
  let R := SimpleProjectiveCovers.choose k D
  let := TensorFunctor.colimits k (F := u)
  have rk (X : A) (Y : D) : Module.finrank k (L.obj X ⟶ Y) =
      Module.finrank k (X ⟶ u.obj Y) := by
    let f := (Linear.leftComp k (u.obj Y) (a.unit.app X)).comp
      (u.mapLinearMap k (X := L.obj X) (Y := Y))
    exact (LinearEquiv.ofBijective f (a.homEquiv X Y).bijective).finrank_eq
  have eq (x : SimpleClass A) : fpDim k (L.obj ((P).obj x)) =
      ∑ s : SimpleClass D, (Module.finrank k ((P).obj x ⟶ u.obj s.rep) : ℝ) * fpDim k (R.obj s) := by
    have := a.map_projective _ ((P).isCover x).projective
    simp only [← rk,fpDim_eq_dimensionCharacter]
    exact (QuasiTensorStructure.projective_dimension k R _).symm
  simp_rw [eq,Finset.sum_mul]
  rw [Finset.sum_comm,globalFPDim_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have t := (IsTensorFunctor.toQuasiTensorStructure k u).finiteFPDim_map k s.rep
  rw [← t,(P).fpDim_sum_hom k,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _


variable {B C : Type*} [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
    (m : ∀ X : A, u.essImage X ↔ j.essImage (i.obj X))
include m

/-- Every map across the two subcategories descends uniquely to the
maximal quotient in their intersection, even for nonsemisimple images. -/
theorem quotient_hom (X : A) {Y : B} (y : j.essImage Y) :
    Module.finrank k (i.obj (u.obj (L.obj X)) ⟶ Y) = Module.finrank k (i.obj X ⟶ Y) := by
  let := TensorFunctor.colimits k (F := i)
  have := quotient_epi (k := k) u a X
  refine (LinearEquiv.ofBijective (Linear.leftComp k Y (i.map (a.unit.app X)))
    ⟨fun _ _ e => (cancel_epi (i.map (a.unit.app X))).mp e,?_⟩).finrank_eq
  intro f
  have im := IsTensorFunctor.essImage_of_epi k i (factorThruImage f)
  have jm := (TensorFunctor.image_subcategory k j).subquotient
    ⟨image f,image.ι f,𝟙 _,inferInstance,inferInstance⟩ y
  obtain ⟨Z,⟨e⟩⟩ := im
  have je : j.essImage (i.obj Z) := (TensorFunctor.image_subcategory k j).subquotient
    ⟨_,e.hom,𝟙 _,inferInstance,inferInstance⟩ jm
  obtain ⟨R,⟨r⟩⟩ := (m Z).mpr je
  let b := i.mapIso r ≪≫ e
  obtain ⟨g,hg⟩ := i.map_surjective (factorThruImage f ≫ b.inv)
  obtain ⟨h,rfl⟩ := (a.homEquiv X R).surjective g
  rw [Adjunction.homEquiv_unit,i.map_comp] at hg
  refine ⟨i.map (u.map h) ≫ b.hom ≫ image.ι f,?_⟩
  change i.map _ ≫ i.map _ ≫ b.hom ≫ image.ι f = _
  rw [← Category.assoc,hg,Category.assoc,Iso.inv_hom_id_assoc,image.fac]


variable [Fintype (SimpleClass A)] [Fintype (SimpleClass C)]
local notation "Q" => SimpleProjectiveCovers.choose k C

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The regular weight of the unit measures the full intersection,
including the projective multiplicities. -/
theorem unit_weight_general : pairWeight (k := k) i j (𝟙_ B) = globalFPDim k D := by
  rw [← quotient_regular (k := k) u a,pairWeight]
  refine Finset.sum_congr rfl fun x _ => ?_
  let X := i.obj (u.obj (L.obj ((P).obj x)))
  have eq (y : SimpleClass C) :
      Module.finrank k (i.obj ((P).obj x) ⊗ j.obj ((Q).obj y) ⟶ 𝟙_ B) =
        Module.finrank k (j.obj ((Q).obj y) ⟶ (ᘁX : B)) := by
    let Y := j.obj ((Q).obj y)
    have z := (TensorFunctor.image_subcategory k j).dual (X := Y) ⟨_,⟨Iso.refl _⟩⟩
    rw [(tensorRightHomLinearEquiv k _ Y (Yᘁ) _).finrank_eq,
      (Linear.homCongr k (Iso.refl _) (λ_ (Yᘁ : B))).finrank_eq,
      ← quotient_hom (k:=k) u a m _ z.2,
      ← (Linear.homCongr k (Iso.refl _) (λ_ (Yᘁ : B))).finrank_eq,
      ← (tensorRightHomLinearEquiv k _ Y (Yᘁ) _).finrank_eq,
      (tensorLeftHomLinearEquiv k Y (ᘁX) X _).finrank_eq,
      (Linear.homCongr k (Iso.refl _) (ρ_ _)).finrank_eq]
  have d : fpDim k (ᘁX : B) = fpDim k (L.obj ((P).obj x)) := by
    let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
    let := Fintype.ofFinite (SimpleClass B)
    have z : fpDim k ((ᘁX)ᘁ : B) = fpDim k (ᘁX : B) := by
      rw [fpDim_eq_dimensionCharacter,fpDim_eq_dimensionCharacter]
      exact GrothendieckRing.fpDim_dual k (ᘁX : B)
    rw [← z,fpDim_iso k (rightDualIso (HasRightDual.exact (X := (ᘁX : B)))
      (HasLeftDual.exact (Y := X)))]
    unfold X
    rw [(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
      (IsTensorFunctor.toQuasiTensorStructure k u).finiteFPDim_map k]
  have mem : j.essImage X := (m _).mp ⟨_,⟨Iso.refl _⟩⟩
  have w : weight (k := k) j (ᘁX) = fpDim k (ᘁX : B) := by
    obtain ⟨Y,⟨e⟩⟩ := (TensorFunctor.image_subcategory k j).dual mem |>.1
    rw [← weight_iso j e,← fpDim_iso k e,(IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k,
      (Q).fpDim_sum_hom k]
    simp only [weight,rank_map (k := k) j]
  rw [← d,← w,weight,Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [eq,mul_right_comm]


omit a m

/-- FP dimension of the common tensor subcategory, realized inside A. -/
noncomputable def commonDim (k : Type l) [Field k] [IsAlgClosed k]
    {A B C : Type*} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full] : ℝ :=
  let S : ObjectProperty A := fun X => j.essImage (i.obj X)
  letI := ((TensorFunctor.image_subcategory k j).pullback i).finiteTensorCategory k
  globalFPDim k S.FullSubcategory

theorem unit_weight : pairWeight (k := k) i j (𝟙_ B) = commonDim k i j := by
  let S : ObjectProperty A := fun X => j.essImage (i.obj X)
  let s := (TensorFunctor.image_subcategory k j).pullback i
  let := s.isMonoidal
  let := s.finiteTensorCategory k
  let := s.isTensorFunctor_inclusion k
  let := s.preservesFiniteLimits_ι
  let := FiniteLeftAdjoint.isRightAdjoint k S.ι
  apply unit_weight_general S.ι (Adjunction.ofIsRightAdjoint S.ι)
  intro X
  constructor
  · rintro ⟨Z,⟨e⟩⟩
    exact s.ofIso e.symm Z.property
  intro hx
  exact ⟨⟨X,hx⟩,⟨Iso.refl _⟩⟩

end CatLib.FiniteFactorization
