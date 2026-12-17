/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:56:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DeligneTowers
public import CatLib.FusionCategory.Witt.IntegralBraided
public import CatLib.FusionCategory.Dimension.IntegralSubcategory

/-! # Nilpotence passes to full fusion subcategories

The intrinsic upper central series is contained in the ambient one at
every stage. In particular the integral part of any nilpotent braided
fusion category in characteristic zero is group-theoretical.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

theorem upperCentral_underlying (n : ℕ) (Y : S.Category) (h : tensorUpperCentral n Y) :
    tensorUpperCentral n Y.obj := by
  induction n generalizing Y with
  | zero => trivial
  | succ n ih =>
    let := SimpleClass.fintype k S.Category
    let : S.property.ι.PreservesMonomorphisms :=
      S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
    let F := S.property.ι
    let B := fusionBasedRingData (C := C) k
    let K := ClosedSimpleClasses.generated k
      {l | ∃ i, i ∈ B.upperCentralSeries n ∧ B.coeff i (B.dual i) l ≠ 0}
    have eq : tensorUpperCentral (C := C) (n+1) = K.property := by
      rw [tensorUpperCentral,tensorUpperCentral_support k C n]
      exact adjointSubcategory_support k _
    let P := K.comapTensor F
    rw [eq]
    apply (K.comapTensor_property F Y).mp
    apply h P.property P.isTensor (P.isTensor.serre k)
    rintro V ⟨X,hX,sx,⟨e⟩⟩
    apply P.isTensor.of_iso e.symm
    apply (K.comapTensor_property F _).mpr
    rw [← eq]
    exact fun _ _ _ closed => closed _ ⟨X.obj,ih X hX,S.simple_underlying X,⟨Iso.refl _⟩⟩

theorem nilpotent_of_ambient (nil : IsNilpotentFusion C) : IsNilpotentFusion S.Category := by
  let := SimpleClass.fintype k S.Category
  obtain ⟨n,h⟩ := nil
  refine ⟨n,fun X => ⟨fun hX => ?_,units_le_upperCentral n X⟩⟩
  have u := (simpleSupport_unit_iff k _).mpr ((h _).mp (S.upperCentral_underlying n X hX))
  apply (simpleSupport_unit_iff k X).mp
  rintro i ⟨f,hf⟩
  apply S.simpleEquiv.injective
  apply Subtype.ext
  refine (u _ ⟨(S.underlyingRepIso i).hom ≫ S.property.ι.map f,?_⟩).trans S.unit_label.symm
  intro z
  apply hf
  apply S.property.ι.map_injective
  rwa [Functor.map_zero,← cancel_epi (S.underlyingRepIso i).hom,comp_zero]

end CatLib.ClosedSimpleClasses
