/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:28:41 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Table
public import CatLib.TensorCategory.Module.FiniteFunctorCategory

/-! # The width of the mixed Gram for two algebra presentations

Evaluation at the regular module identifies the mixed functor category with
left actions on right modules. The ranks of the two module categories determine
their central vectors, so the number of simple bimodules is their overlap.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter

open CategoryTheory MonoidalCategory MonoidalLeftAction Actions
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C)

private def algebraModules (r : Model) (A : Mon C) (sa : IsSeparableAlgebraObject A.X)
    (oa : GoldenRatio.HasMultiplicities H.e r.profile A.X) :
    SemisimpleModuleModel.{u} ℂ C := by
  let unit : (H.e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
  have conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
    (Linear.homCongr ℂ unit.symm (Iso.refl _)).finrank_eq.trans
      ((oa 0).trans r.profile_unit)
  have rk := r.rank_of_algebra ℂ H.e unit H.sd H.fusion A sa oa
  have pos : 0 < r.rank := Fin.pos r.root
  let := RightModules.finiteAbelian ℂ A
  exact ⟨RightModules A.X, RightModules.semisimple_of_fusion ℂ sa,
    (Nat.card_pos_iff.mp (rk.symm ▸ pos)).1,
    RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sa conn⟩

private theorem algebra_column (r : Model) (A : Mon C) (sa : IsSeparableAlgebraObject A.X)
    (oa : GoldenRatio.HasMultiplicities H.e r.profile A.X)
    {a : Fin 29 → ℕ} (ha : IsFixed a) (ra : heckeRank a = r.rank) :
    (h.partner (algebraModules H r A sa oa)).m = a := by
  let unit : (H.e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
  apply heckeRank_injective (h.partner _).fixed ha
  rw [h.heckeRank_partner H, ra]
  exact r.rank_of_algebra ℂ H.e unit H.sd H.fusion A sa oa

include h in
/-- The number of simple left `A`-objects among right `B`-modules is
`overlap a b`, where `a` and `b` are the fixed vectors of the two ranks. -/
theorem width_of_profiles (r s : Model) (A B : Mon C)
    (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X)
    (oa : GoldenRatio.HasMultiplicities H.e r.profile A.X)
    (ob : GoldenRatio.HasMultiplicities H.e s.profile B.X)
    {a b : Fin 29 → ℕ} (ha : IsFixed a) (hb : IsFixed b)
    (ra : heckeRank a = r.rank) (rb : heckeRank b = s.rank) :
    Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X)) = overlap a b := by
  have mixed := h.mixed (algebraModules H r A sa oa) (algebraModules H s B sb ob)
  rw [h.algebra_column H r A sa oa ha ra, h.algebra_column H s B sb ob hb rb] at mixed
  exact (Nat.card_congr
    (SimpleClass.equivOfEquivalence (RightExactModuleFunctor.evaluate ℂ A B))).symm.trans mixed

include h in
/-- The two rank-eight presentations have central vector `candidate 2 0`
and the mixed Gram has exactly eight columns. -/
theorem eight_width (r : Model) (rank : r.rank = 8) (A B : Mon C)
    (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X)
    (oa : GoldenRatio.HasMultiplicities H.e r.profile A.X)
    (ob : GoldenRatio.HasMultiplicities H.e r.profile B.X) :
    Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X)) = 8 := by
  have fixed : IsFixed (candidate 2 0) := candidate_fixed (by decide) (by decide)
  have ra : heckeRank (candidate 2 0) = r.rank := (rank_table 3).1.trans rank.symm
  exact (h.width_of_profiles H r r A B sa sb oa ob fixed fixed ra ra).trans
    (rank_table 3).2.1

end CatLib.MoritaClassification.HeckeCenter
