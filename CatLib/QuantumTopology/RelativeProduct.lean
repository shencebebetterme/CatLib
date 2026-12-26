/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:56:13 +08:00
-/
module

public import CatLib.QuantumTopology.Marked
public import CatLib.QuantumTopology.FPDimension
public import CatLib.FusionCategory.Witt.ThreeFactors
public import CatLib.FusionCategory.ModularExtension.Relative.Product
import CatLib.FusionCategory.ModularExtension.Relative.ProductExists
import CatLib.FusionCategory.Center.FPDimension

/-! # Relative products over super vector spaces and addition in the Witt group

The gluing algebra yields three embeddings into a common Drinfeld centre.
Their dimensions exhaust the centre. The third embedding has reversed
braiding and hence contributes the negative of the output class.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory Fermionic Witt
open StandardForms.GaloisSignature
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000

variable {B : SuperWitt.Model ℂ}

theorem fusionOver (B : SuperWitt.Model ℂ) : IsBraidedFusionOver ℂ B.base.F := by
  refine ⟨AdmitsFusion.ofExisting ℂ (SVec ℂ), AdmitsFusion.ofExisting ℂ B.C, B.base.additive, B.base.linear,
    B.base.ff.full, B.base.ff.faithful, ?_⟩
  exact funext fun X => propext ((B.base.transparent X).trans (mugerCenter_iff X).symm)

/-- A central embedding stays fully faithful before forgetting the half-braidings. -/
private def embedding {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] {F : Type 1} [Category.{0} F]
    [FusionCategory ℂ F] (a : M ⥤ CatLib.TensorCategory.DrinfeldCenter F) [a.Braided]
    (h : CatLib.TensorCategory.IsCentralEmbedding a) : LinearBraidedEmbedding ℂ M (center ℂ F).C := by
  have := h.full
  have := h.faithful
  have := h.additive
  have := h.linear
  let U := CatLib.TensorCategory.DrinfeldCenter.forget F
  have : (CatLib.TensorCategory.DrinfeldCenter.forget F).Faithful :=
    inferInstanceAs (Center.forget F).Faithful
  exact {
    F := a
    additive := ⟨fun {X Y f g} => Center.ext _ _
      (congrArg U.map (a.map_add (f := f) (g := g)))⟩
    linear := ⟨fun f x => Center.ext _ _
      (congrArg U.map (a.map_smul x f))⟩
    braided := inferInstanceAs a.Braided
    ff := Functor.FullyFaithful.ofCompFaithful
      (Functor.FullyFaithful.ofFullyFaithful (a ⋙ CatLib.TensorCategory.DrinfeldCenter.forget F)) }

variable (M : Extension B) (N : Extension (SuperWitt.sVec ℂ)) (Z : Extension B)

/-- The gluing condition for the actual marked embeddings. -/
abbrev RelativeProduct : Prop :=
  CatLib.FusionCategory.IsRelativeProduct B.base.F (𝟭 (SVec ℂ)) M.i.F N.i.F Z.i.F
    (B.base.F ⋙ Z.i.F)

theorem exists_relativeProduct : ∃ Z : Extension B, RelativeProduct M N Z := by
  obtain ⟨U, hu⟩ := CatLib.FusionCategory.exists_isRelativeProduct (fusionOver B)
    (minimalExtension M) (minimalExtension N)
  obtain ⟨Z, rfl⟩ := minimalExtension_surjective B U
  exact ⟨Z, hu⟩

/-- Transport the gluing presentation along an equivalence over the base.
Both the ambient category and the comparison of markings may change. -/
theorem RelativeProduct.of_over {M : Extension B} {N : Extension (SuperWitt.sVec ℂ)}
    {U Z : Extension B} (h : RelativeProduct M N U) (e : U.i.Over Z.i) :
    RelativeProduct M N Z := by
  let := AdmitsFusion.ofExisting ℂ (SVec ℂ)
  have := B.base.ff.full
  have := B.base.ff.faithful
  let := AdmitsFusion.ofExisting ℂ M.X.C
  let := AdmitsFusion.ofExisting ℂ N.X.C
  have := M.i.ff.full
  have := M.i.ff.faithful
  have := N.i.ff.full
  have := N.i.ff.faithful
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, T, _, _, _, hd, he⟩ :=
    h.exists_isEquivalentExtension_glue
  exact CatLib.FusionCategory.isRelativeProduct_of_isEquivalentExtension_glue (fusionOver B)
    (minimalExtension M).isMinimalExtension (minimalExtension N).isMinimalExtension
    T hd (he.trans ((equivalentExtension_iff U.i Z.i).mpr e))

theorem relativeProduct_witt (h : RelativeProduct M N Z) :
    classOf M.X + classOf N.X = classOf Z.X := by
  let := AdmitsFusion.ofExisting ℂ B.C
  let := AdmitsFusion.ofExisting ℂ (SVec ℂ)
  have := B.base.ff.full
  have := B.base.ff.faithful
  obtain ⟨F, cat, pre, lin, mon, mp, ml, hf, a, ba, b, bb, z, bz, t⟩ :=
    h.exists_isCentralTriple
  obtain ⟨r⟩ := CatLib.AdmitsMultitensor.hasDuals (k := ℂ) (C := F)
  let := AdmitsFusion.withDuals ℂ F
  let i := embedding a t.isCentralEmbedding_left
  let j := embedding b t.isCentralEmbedding_right
  let l : LinearBraidedEmbedding ℂ Z.X.reverse.C (center ℂ F).C :=
    embedding z t.isCentralEmbedding_rev
  have d : fusionGlobalFPDim (C := F) ℂ =
      fusionGlobalFPDim (C := B.C) ℂ * fusionGlobalFPDim (C := SVec ℂ) ℂ ^ 2 := by
    rw [← fpDimCat ℂ F, ← fpDimCat ℂ B.C, ← fpDimCat ℂ (SVec ℂ)]
    exact t.FPdimCat_eq
  have e := add_three_of_centralizes (X := M.X) (Y := N.X) (Z := Z.X.reverse)
    (T := center ℂ F) i j l t.centralize_left_right t.centralize_left_rev
    t.centralize_right_rev (by
      have dN : 2 * fusionGlobalFPDim (C := SVec ℂ) ℂ = fusionGlobalFPDim (C := N.X.C) ℂ :=
        (SuperWitt.isMinimalExtension_iff N.i).mp N.minimal
      change _ * fusionGlobalFPDim (C := Z.X.C) ℂ = _
      rw [← (SuperWitt.isMinimalExtension_iff M.i).mp M.minimal, ← dN,
        ← (SuperWitt.isMinimalExtension_iff Z.i).mp Z.minimal,
        FusionCenter.globalFPDim_center ℂ, d, SVec.globalFPDim]
      ring)
  rw [reverse_class, center_zero, ← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

end CatLib.QuantumTopology
