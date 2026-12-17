/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ExceptionalAlgebras
public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Moving the exceptional algebra between tensor presentations

The coordinates are needed only on the principal even category.
We transport the separable multiplication and its uniqueness, so
no choices of trivalent bases are needed on a reconstructed dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.AlgebraX5
open CategoryTheory MonoidalCategory Limits
open scoped goldenRatio Classical
attribute [local instance] Abelian.hasFiniteBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

def Presentation (U : C) : Prop :=
  ∃ B : Mon C, Nonempty (B.X ≅ (𝟙_ C) ⊞ U) ∧
    Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧ IsSeparableAlgebraObject B.X ∧
    ∀ A : Mon C, (A.X ≅ (𝟙_ C) ⊞ U) → IsSeparableAlgebraObject A.X → Nonempty (A ≅ B)

theorem Presentation.map {U : C} (p : Presentation U) (E : C ≌ D)
    [E.functor.Monoidal] [E.functor.Linear ℂ] {V : D} (f : E.functor.obj U ≅ V) :
    Presentation V := by
  let := E.inverseMonoidal
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨B,⟨iso⟩,conn,sep,unique⟩ := p
  let P := E.functor.mapMon.obj B
  let a : P.X ≅ (𝟙_ D) ⊞ V := E.functor.mapIso iso ≪≫ E.functor.mapBiprod _ _ ≪≫
    biprod.mapIso (Functor.Monoidal.εIso E.functor).symm f
  let g : E.inverse.obj V ≅ U :=
    E.inverse.mapIso f.symm ≪≫ (E.unitIso.app U).symm
  have pull (X : Mon D) (s : X.X ≅ (𝟙_ D) ⊞ V) (h : IsSeparableAlgebraObject X.X) :
      Nonempty (E.inverse.mapMon.obj X ≅ B) :=
    unique _ (E.inverse.mapIso s ≪≫ E.inverse.mapBiprod _ _ ≪≫
      biprod.mapIso (Functor.Monoidal.εIso E.inverse).symm g) (h.map E.inverse X.X)
  have sp := sep.map E.functor B.X
  refine ⟨P, ⟨a⟩, ?_, sp, fun X s h => ?_⟩
  · let L := LinearEquiv.ofBijective (E.functor.mapLinearMap ℂ (X := 𝟙_ C) (Y := B.X))
      (E.fullyFaithfulFunctor.map_bijective _ _)
    exact (Linear.homCongr ℂ (Functor.Monoidal.εIso E.functor) (Iso.refl P.X)).finrank_eq.trans
      (L.finrank_eq.symm.trans conn)
  · exact ⟨E.fullyFaithfulInverse.mapMon.preimageIso
      ((pull X s h).some ≪≫ (pull P a sp).some.symm)⟩

theorem transport (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear ℂ]
    (cells : ∀ i : SimpleClass C, fusionFPDim ℂ i.rep = 3 + 6*φ → Nonempty (Cells i.rep))
    (e : Fin 7 ≃ SimpleClass D) (dims : Row.r2.Realizes e) : Presentation (e 5).rep := by
  obtain ⟨i,hi⟩ := (SimpleClass.equivOfEquivalence E).surjective (e 5)
  let f : E.functor.obj i.rep ≅ (e 5).rep :=
    (SimpleClass.mapRepIso E.functor i).symm ≪≫ eqToIso (congrArg SimpleClass.rep hi)
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have d : fusionFPDim ℂ i.rep = 3 + 6*φ := by
    rw [← fusionFPDim_map ℂ E.functor (fun X Y => (Functor.Monoidal.μIso E.functor X Y).symm)
      (Functor.Monoidal.εIso E.functor).symm, fusionFPDim_iso ℂ f]
    erw [dims (5 : Fin 7)]
    change ((3 : ℕ) : ℝ) + (6 : ℕ) * φ = _
    norm_num
  exact Presentation.map (cells i d).some.proposition8_1 E f

theorem Presentation.rank_six (e : Fin 7 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)
    (p : Presentation (e 5).rep)
    (fusion : ∀ i j, fusionMultiplicity ℂ (e i).rep (e 5).rep (e j).rep = RankSix.rightX5 i j) :
    ∃ B : Mon C, (∀ i, Module.finrank ℂ ((e i).rep ⟶ B.X) = RankSix.support i) ∧
      Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧ IsSeparableAlgebraObject B.X ∧
      Nat.card (SimpleClass (RightModules B.X)) = 6 := by
  obtain ⟨B, ⟨g⟩, conn, sep, _⟩ := p
  have support (i : Fin 7) : Module.finrank ℂ ((e i).rep ⟶ B.X) = RankSix.support i := by
    have add := (homToBiconeEquiv ℂ (BinaryBiproduct.bicone (𝟙_ C) (e 5).rep)
      biprod.total (e i).rep).finrank_eq.trans (Module.finrank_prod ..)
    rw [(Linear.homCongr ℂ (Iso.refl _) g).finrank_eq, add,
      ← (Linear.homCongr ℂ (Iso.refl (e i).rep) unit).finrank_eq,
      simpleClass_hom_finrank, simpleClass_hom_finrank]
    simp [RankSix.support]
  exact ⟨B, support, conn, sep, RankSix.rank_of_algebra ℂ e unit fusion B sep support⟩

end CatLib.MoritaClassification.AlgebraX5
