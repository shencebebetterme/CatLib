/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:14:46 +08:00
-/
import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryWitt

/-! # The unitary sixteen-fold way on marked classes -/

open CategoryTheory CatLib CatLib.TensorCategory

noncomputable section

example : Mext (SVec ℂ) ≃* Multiplicative (ZMod 16) := Mext.cyclicEquiv

example : CategoryTheory.Center.IsInherited ℂ (SVec ℂ) ∧
    ∃ E : ModularExtension (SVec ℂ),
      LinearBraidedEquivalence.Over ℂ (Center.ofBraided (SVec ℂ)) E.ι ∧ E.cls = 1 :=
  ⟨CategoryTheory.Center.isInherited ℂ (SVec ℂ), Mext.exists_center⟩

example (A G : ModularExtension (SVec ℂ)) :
    ∃ R : ModularExtension (SVec ℂ), IsProductOverSVec A G R ∧ A.cls * G.cls = R.cls := by
  obtain ⟨R, h⟩ := Mext.exists_product A G
  exact ⟨R, h, (Mext.mul_eq_iff A G R).mpr h⟩

example (A G : ModularExtension (SVec ℂ)) :
    LinearBraidedEquivalence.Over ℂ A.ι G.ι ↔
      Witt.StablyEquivalent A.toMinimal.X G.toMinimal.X :=
  Mext.mk_eq_iff.symm.trans (Mext.cls_eq_iff_stablyEquivalent A G)

example (A G R : ModularExtension (SVec ℂ)) (h : IsProductOverSVec A G R)
    {P : Type*} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [MonoidalPreadditive P] [MonoidalLinear ℂ P] [BraidedCategory P]
    (T : A.carrier × G.carrier ⥤ P) [T.Monoidal] (hd : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T) :
    ∃ W : Witt.Model ℂ, Nonempty (LinearBraidedEquivalence ℂ W.C P) ∧
      Witt.StablyEquivalent R.toMinimal.X W :=
  Mext.witt_deligne h T hd hb

-- The action exists on the original unitary quotient. No initial extension is required.
example {B : Type*} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [AdmitsFusion ℂ B] [DaggerCategory B] [DaggerLinear B]
    [IsUnitaryBraidedFusion B] [RightRigidCategory B] (θ : 𝟭 B ≅ 𝟭 B)
    (h : IsSuperModular B θ) :
    ∃ _ : MulAction (Mext (SVec ℂ)) (Mext B),
      (∀ (A : ModularExtension B) (G : ModularExtension (SVec ℂ)),
        ∃ R : ModularExtension B, IsProductOverSVec A G R) ∧
      (∀ (A : ModularExtension B) (G : ModularExtension (SVec ℂ)) (R : ModularExtension B),
        G.cls • A.cls = R.cls ↔ IsProductOverSVec A G R) ∧
      ∀ x y : Mext B, ∃! g : Mext (SVec ℂ), g • x = y := by
  obtain ⟨s⟩ := SuperCenter.slightlyDegenerate_iff.mpr h.2.2
  exact ⟨Mext.relativeAction s, Mext.exists_product_overSVec s, Mext.smul_eq_iff s,
    Mext.existsUnique_smul_eq s⟩
