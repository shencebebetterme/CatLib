/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:44:13 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPairingChange
public import CatLib.FusionCategory.Morita.BrauerPicardUnit

/-! # Units for positive pairings

Choose the equivalence to the regular bimodule to realize the normalized
comparison on the positive section. Both unit constraints then lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
  {M L : PicardModule k C}

local notation "F" => toBrauerPicard k C
local notation "𝒫" => Center.ofBraided C
local notation "℘" => positiveNormalization k C
attribute [local instance] rightDual

open BrauerPicard (ofProduct)
open PositivePairing (comparison)
open FiniteSemisimpleBimoduleCategory

local notation "I" => regularRepresentative k C
local notation "R" => FiniteSemisimpleBimoduleCategory.regular k C
local instance positiveRegularDual : (R).rightActionDual.IsEquivalence :=
  regular_hasInverse.rightActionDual_isEquivalence

variable (k C)

/-- The regular bimodule comparison can be chosen to agree with the given
trivialization on every positively induced object. -/
theorem exists_positive_unit :
    ∃ α : (I).centralTransport ≅ 𝟭 (Center C), ∃ _ : α.hom.IsMonoidal,
      (∀ X, α.hom.app ((𝒫).obj X) = ((I).positiveIso X).hom) ∧
      ∃ J : BimoduleCategoryEquivalence C C (I).fusionBimodule.carrier (R).carrier,
        (I).translation.PreservedBy (reindexTranslation (P := R)
          (CentralTranslationComparison.regularIdentity C) α) J.functor := by
  let T := (𝒫) ⋙ (I).centralTransport
  let a : T ≅ (𝒫) ⋙ 𝟭 (Center C) :=
    T.leftUnitor.symm ≪≫ (℘).iso I ≪≫ (𝒫).rightUnitor.symm
  have : a.hom.IsMonoidal :=
    inferInstanceAs (T.leftUnitor.inv ≫ ((℘).iso I).hom ≫ (𝒫).rightUnitor.inv).IsMonoidal
  obtain ⟨v,hv⟩ := regular_transport.{u,u+1} k C
  obtain ⟨α,hα,ha⟩ := exists_iso_of_positive v a
  refine ⟨α,hα,fun X => ?_, (hasInverse.{u,u+1} I).exists_equivalence_preserving
    (N := R) (I).translation (reindexTranslation (P := R)
      (CentralTranslationComparison.regularIdentity C) α) (regularRepresentative_equivalence k C)⟩
  rw [ha]
  change 𝟙 _ ≫ ((I).positiveIso X).hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The comparison of the regular representative with the regular bimodule. -/
def positiveUnitEquivalence :
    BimoduleCategoryEquivalence C C (I).fusionBimodule.carrier (R).carrier :=
  (exists_positive_unit k C).choose_spec.choose_spec.2.choose

/-- The bimodule equivalence is oriented from the positive module to the unit. -/
def positiveUnitIso : (F).obj I ≅ 𝟙_ (BrauerPicard k C) :=
  asIso (BrauerPicard.ofEquivalence (M := (I).positiveBimodule) (N := BrauerPicard.regular k C)
    (positiveUnitEquivalence k C))

variable {k C}

/-- A left unit constraint lifts to the module category. -/
theorem IsModuleProduct.lift_leftUnit {T : PositivePairing I M L} (hT : IsModuleProduct.{u,u+1} T) :
    ∃ a : L ⟶ M, ofProduct T ≫ (F).map a =
      (positiveUnitIso k C).hom ▷ M.positiveBimodule ≫ (λ_ M.positiveBimodule).hom := by
  apply lift_triangle
  intro J e
  let A := positiveUnitEquivalence k C
  have d := (BrauerPicard.isProductMap_iff T (BrauerPicard.leftAction M.positiveBimodule)
      A (.refl C C M.fusionBimodule.carrier) J).mpr
    (by erw [BrauerPicard.ofProduct_leftAction, BrauerPicard.ofEquivalence_refl, tensorHom_id]; exact e)
  let γ := L.translation.changeIso M.translation J
  let α := (exists_positive_unit k C).choose
  have hα : α.hom.IsMonoidal := (exists_positive_unit k C).choose_spec.choose
  have ht := (exists_positive_unit k C).choose_spec.choose_spec
  have w := ((PositivePairing.realizes T).leftUnit_iff (hasInverse.{u,u+1} M)
    α γ A J ht.2.choose_spec (L.translation.changeIso_preservedBy M.translation J)).mp d
  intro X
  apply (cancel_epi ((comparison T).hom.app ((𝒫).obj X))).mp
  erw [← Category.assoc, w, ht.1, (isModuleProduct_iff T).mp hT X]

/-- A right unit constraint lifts to the module category. -/
theorem IsModuleProduct.lift_rightUnit {T : PositivePairing M I L} (hT : IsModuleProduct.{u,u+1} T) :
    ∃ a : L ⟶ M, ofProduct T ≫ (F).map a =
      M.positiveBimodule ◁ (positiveUnitIso k C).hom ≫ (ρ_ M.positiveBimodule).hom := by
  apply lift_triangle
  intro J e
  let A := positiveUnitEquivalence k C
  have d := (BrauerPicard.isProductMap_iff T (BrauerPicard.rightAction M.positiveBimodule)
      (.refl C C M.fusionBimodule.carrier) A J).mpr
    (by erw [BrauerPicard.ofProduct_rightAction, BrauerPicard.ofEquivalence_refl, id_tensorHom]; exact e)
  let γ := L.translation.changeIso M.translation J
  let α := (exists_positive_unit k C).choose
  have hα : α.hom.IsMonoidal := (exists_positive_unit k C).choose_spec.choose
  have ht := (exists_positive_unit k C).choose_spec.choose_spec
  have w := ((PositivePairing.realizes T).rightUnit_iff (hasInverse.{u,u+1} M)
    α γ A J ht.2.choose_spec (L.translation.changeIso_preservedBy M.translation J)).mp d
  intro X
  apply (cancel_epi ((comparison T).hom.app ((𝒫).obj X))).mp
  rw [← Category.assoc, w, (isModuleProduct_iff T).mp hT X]
  exact ((α.hom.naturality (M.positiveIso X).hom).symm.trans
    (congrArg (_ ≫ ·) (ht.1 X)))

end CatLib.PicardModule
