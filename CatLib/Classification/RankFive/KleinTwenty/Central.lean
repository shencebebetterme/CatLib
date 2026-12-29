/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:06:52 +08:00
-/
module

public import CatLib.Classification.RankFive.KleinTwenty.Lifts
public import CatLib.FusionCategory.Codegree.PositivePivot
public import CatLib.FusionCategory.Core.Nondegenerate
public import CatLib.FusionCategory.Dimension.RowCentralizer
public import CatLib.FusionCategory.Grading.SimpleStabilizer

/-! # The central Tannakian subcategory in the Klein case

Every invertible fixes the negative-character summand by the overlap
formula and centralizes it by the transferred character. The stabilizer
therefore lies in its own centralizer, with positive symmetry.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.KleinTwenty
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

local notation "T" => Integral.Residual.klein20.record.rule
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "X" => e 4
local notation "P" => invertibles ℂ C
local notation "L" => SimpleClass (Center C)
local notation "Z" => invertibles ℂ (Center C)
open Restriction InducedUnit ModularDimension

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    {b : SimpleClass (Center C)} (hb : ∀ g : SimpleClass C, g ≠ e 4 → coeff b g = 1)
include h

include hb in
theorem stabilizer (j : L) (hj : IsTensorInvertible j.rep) :
    Nonempty (j.rep ⊗ b.rep ≅ b.rep) := by
  let := hj.isEquivalence_tensorLeft
  let : Simple (j.rep ⊗ b.rep) := simple_obj (tensorLeft j.rep) b.rep
  let c := SimpleClass.of (j.rep ⊗ b.rep)
  let t : c.rep.1 ≅ j.rep.1 ⊗ b.rep.1 := (Center.forget C).mapIso (SimpleClass.repOfIso _)
  have ne (i : Fin 5) (hi : i ≠ 4) : e i ≠ X := fun a => hi (e.injective a)
  have one (i : Fin 5) (hi : i ≠ 4) : coeff c (e i) = 1 := by
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    have a : IsTensorInvertible j.rep.1 := hj.map (Center.forget C)
    let Y := (j.rep.1ᘁ : C) ⊗ (e i).rep
    have dy : IsTensorInvertible Y := (a.dual _).tensor ((line_iff h _).mpr (ne i hi))
    let := dy.simple
    let g := SimpleClass.of Y
    have ng := (line_iff h g).mp (dy.of_iso (SimpleClass.repOfIso Y).symm)
    have hom := tensorLeftHomLinearEquiv ℂ (e i).rep j.rep.1 (j.rep.1ᘁ : C) b.rep.1
    exact (Linear.homCongr ℂ (Iso.refl (e i).rep) t).finrank_eq.trans
      (hom.finrank_eq.symm.trans
        ((Linear.homCongr ℂ (SimpleClass.repOfIso Y) (Iso.refl b.rep.1)).finrank_eq.symm.trans
          (hb g ng)))
  have cb : c = b := unique_overlap h hb (ne 0 (by decide)) (ne 1 (by decide))
    (fun eq => (by decide : (0 : Fin 5) ≠ 1) (e.injective eq))
    (by rw [one _ (by decide)]; decide) (by rw [one _ (by decide)]; decide)
  exact ⟨(SimpleClass.repOfIso _).symm ≪≫ eqToIso (congrArg SimpleClass.rep cb)⟩

theorem centralizer {π : PivotalStructure C} (hs : π.IsSpherical)
    (hp : ∀ i : I, pivotalDimension ℂ π i.rep = (fusionFPDim ℂ i.rep : ℂ))
    (line : Line π b (near h).negativeCharacter) : (Z).centralizer.mem b := by
  let r := ribbonCenterOfSpherical ℂ π hs
  have ht : CenterTwistInducedBy π r.toBraidingTwist := centerBraidingTwist_induced π
  let χ (j : L) := (near h).negativeCharacter (GrothendieckRing.of j.rep.1)
  have row (j : L) : r.sMatrix ℂ b j = ribbonSimpleDimensionOver ℂ r b * χ j := by
    have eq := DFunLike.congr_fun (line.row r ht) (GrothendieckRing.of j.rep)
    rw [RingHom.comp_apply,forgetRingHom_of,hopfLinkCharacter_simple,
      ribbonTrace_id_eq_ribbonSimpleDimension] at eq
    exact (div_eq_iff (ribbonSimpleDimension_ne_zero r b)).mp eq.symm |>.trans (mul_comm _ _)
  apply ((Z).mem_centralizer_row_iff r χ row).mpr
  intro j hj
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have inv : IsTensorInvertible j.rep.1 :=
    IsTensorInvertible.map hj (Center.forget C)
  let := inv.simple
  let g := SimpleClass.of j.rep.1
  have ng := (line_iff h g).mp (inv.of_iso (SimpleClass.repOfIso _).symm)
  unfold χ
  rw [← GrothendieckRing.of_iso (SimpleClass.repOfIso j.rep.1),(near h).negative_ordinary ng,
    fusionFPDim_iso ℂ (SimpleClass.repOfIso j.rep.1),← ribbonTrace_id_eq_ribbonSimpleDimensionOver,
    centerDimension_eq_pivotalDimension π r ht,π.fpDim_of_simples hp]

theorem tannakian : (Z).Tannakian := by
  obtain ⟨π,hs,hp,b,line,_,hb⟩ := negative h
  have z := centralizer h hs hp line
  have sym : (Z) ≤ (Z).centralizer := by
    intro j hj
    exact (Z).centralizer.mul _ _ _ z ((Z).centralizer.dual b z)
      (Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
        ((fusion_coeff_ne_zero_iff ℂ _ _ _).mp
          ((invertible_occurs_dual_iff ℂ hj b).mpr (stabilizer h hb j hj)))))
  exact (Z).tannakian_of_stabilizer sym b
    (fun j hj => (z j.rep (((Z).simple_rep j).mpr hj)).symm) (stabilizer h hb)

end CatLib.RankFive.KleinTwenty
