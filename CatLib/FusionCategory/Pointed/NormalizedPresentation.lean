/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:30:51 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classification
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.GroupTheory.AssociatorNormalization
public import CatLib.Models.GradedVec.Twist.Gauge
public import CatLib.Models.GradedVec.Twist.Dimension
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence

/-! # Normalized pointed presentations and their centers

Changing the tensorator by a two-cochain normalizes the reconstructed
associator. The resulting center equivalence preserves the multiplicity
of the tensor unit in the underlying object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type v} [Category.{u} C]

/-- A linear tensor equivalence from a pointed category to a normalized
Vec_G^ω with |G| = FPdim(C). -/
theorem PointedFusionCategory.exists_normalizedPresentation [PointedFusionCategory k C] :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (ω : G → G → G → kˣ)
      (h : IsAssociatorCocycle ω) (_ : IsNormalizedAssociator ω)
      (E : C ≌ TwistedGradedVec ω h), E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
        fusionGlobalFPDim (C := C) k = (Fintype.card G : ℝ) := by
  obtain ⟨G,g,fin,α,hα,F,lin,⟨mon⟩⟩ := exists_twistedGradedEquivalence (C := C) k
  let := Fintype.ofFinite G
  obtain ⟨ω,h,n,j,hj⟩ := hα.exists_normalized
  let := F.inverseMonoidal
  let := TwistedGradedVec.gaugeMonoidal hα h hj
  let E := F.symm.trans (TwistedGradedVec.changeTwist hα h)
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.functor.Linear k := inferInstanceAs
    ((F.inverse ⋙ (TwistedGradedVec.changeTwist hα h).functor).Linear k)
  let : E.functor.Monoidal := inferInstanceAs
    ((F.inverse ⋙ (TwistedGradedVec.changeTwist hα h).functor).Monoidal)
  exact ⟨G,g,_,ω,h,n,E,inferInstance,⟨inferInstance⟩,
    (fusionGlobalFPDim_equivalence k E).trans (TwistedGradedVec.globalFPDim h)⟩

omit [IsAlgClosed k] in
/-- For a tensor equivalence F, the space Hom(UZ,𝟙) is transported to
Hom(U Z(F)(Z),𝟙) by mapping morphisms and composing with the unit constraint. -/
theorem FusionCenter.unitMultiplicity_map {D : Type*} [Category* D]
    [FusionCategory k C] [FusionCategory k D] (F : C ≌ D)
    [F.functor.Linear k] [F.functor.Monoidal] (Z : Center C) :
    Module.finrank k (((braidedEquivalence (k := k) F).equiv.functor.obj Z).1 ⟶ 𝟙_ D) =
      Module.finrank k (Z.1 ⟶ 𝟙_ C) := by
  let : F.functor.Additive := Functor.additive_of_preserves_binary_products _
  let e := LinearEquiv.ofBijective (F.functor.mapLinearMap k (X := Z.1) (Y := 𝟙_ C))
    (F.fullyFaithfulFunctor.map_bijective _ _)
  exact (e.trans (Linear.homCongr k (Iso.refl _) (Functor.Monoidal.εIso F.functor).symm)).finrank_eq.symm

end CatLib
