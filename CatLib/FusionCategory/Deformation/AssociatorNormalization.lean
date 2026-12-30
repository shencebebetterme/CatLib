/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:46:38 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.PresentationOfSimples
public import CatLib.FusionCategory.FusionMultiplicity.PathCoordinates
public import CatLib.FusionCategory.FusionMultiplicity.Gauge
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # Normalizing tensor comparisons at the unit

In a graded presentation the arbitrary choices of bases for `𝟙 ⊗ X`
and `X ⊗ 𝟙` need not give the canonical unitors. Each discrepancy on a
homogeneous line is a unit of the field. The two discrepancies at `𝟙`
agree, so a single rescaling of the tensor comparison removes both.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory FusionChannels
open CatLib.FusionMultiplicity.Rules.Recoupling

variable {I : Type z} {M : Type} {k : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} {C : Type*} [Category.{z} C] [FusionCategory k C]
local notation "L" => GradedVec.line k

/-- Scalar of an automorphism of a line, defined by `f(1) = c • 1`. -/
def lineWeight (a : I) (e : L a ≅ L a) : kˣ :=
  Units.mk0 (lineCoord a (component e.hom a (lineOne a))) (by
    intro hz
    have eq := lineCoord_smul a (component e.hom a (lineOne a))
    rw [hz,zero_smul] at eq
    have he := congrArg (fun f => lineCoord a (component f a (lineOne a))) e.hom_inv_id
    simp only [component_comp,← eq,map_zero,component_id,lineCoord_one] at he
    exact zero_ne_one he)

omit [Fintype I] [DecidableEq I] in
theorem lineWeight_smul (a : I) (e : L a ≅ L a) :
    (lineWeight a e : k) • lineOne a = component e.hom a (lineOne a) :=
  lineCoord_smul _ _

namespace Presentation
variable (P : N.Presentation k C)

/-- Modify a presentation's tensor comparison by the vertex scalars `u`. -/
def rebase (u : I → I → I → kˣ) : N.Presentation k C where
  equivalence := P.equivalence
  linear := P.linear
  unitIso := P.unitIso
  tensorIso X Y := P.tensorIso X Y ≪≫ P.equivalence.functor.mapIso (gaugeTensor N u X Y)
  naturality f g := by
    simp only [Iso.trans_hom,Functor.mapIso_hom,← Category.assoc,P.naturality]
    rw [Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (congrArg _ (gaugeMap_natural N u f g))

theorem rebase_left (u : I → I → I → kˣ) (X : GradedVec k I) :
    ((P.rebase u).leftUnitor X).hom =
      gaugeMap N u⁻¹ (N.tensorUnit k) X ≫ (P.leftUnitor X).hom := by
  apply P.equivalence.functor.map_injective
  simp [leftUnitor,rebase]
  change P.equivalence.functor.map (P.equivalence.functor.preimage _) = _
  simp
  rfl

theorem rebase_right (u : I → I → I → kˣ) (X : GradedVec k I) :
    ((P.rebase u).rightUnitor X).hom =
      gaugeMap N u⁻¹ X (N.tensorUnit k) ≫ (P.rightUnitor X).hom := by
  apply P.equivalence.functor.map_injective
  simp [rightUnitor,rebase]
  change P.equivalence.functor.map (P.equivalence.functor.preimage _) = _
  simp
  rfl

/-- Left unit coefficient on the line of degree `a`. -/
def leftWeight (a : I) : kˣ :=
  lineWeight a ((N.leftUnitor (L a)).symm ≪≫ P.leftUnitor (L a))

/-- Right unit coefficient on the line of degree `a`. -/
def rightWeight (a : I) : kˣ :=
  lineWeight a ((N.rightUnitor (L a)).symm ≪≫ P.rightUnitor (L a))

theorem leftWeight_smul (a : I) :
    (P.leftWeight a : k) • lineOne a =
      component (P.leftUnitor (L a)).hom a
        (N.pure _ _ N.unit a a N.unitSlot (lineOne N.unit) (lineOne a)) :=
  lineWeight_smul a ((N.leftUnitor (L a)).symm ≪≫ P.leftUnitor (L a))

theorem rightWeight_smul (a : I) :
    (P.rightWeight a : k) • lineOne a =
      component (P.rightUnitor (L a)).hom a
        (N.pure _ _ a N.unit a N.unitSlot (lineOne a) (lineOne N.unit)) :=
  lineWeight_smul a ((N.rightUnitor (L a)).symm ≪≫ P.rightUnitor (L a))

/-- The two changes of basis coincide at the vertex `𝟙 ⊗ 𝟙 → 𝟙`. -/
theorem weight_unit : P.leftWeight N.unit = P.rightWeight N.unit := by
  let := P.monoidalCategory
  have h : (P.leftUnitor (N.tensorUnit k)).hom =
      (P.rightUnitor (N.tensorUnit k)).hom := unitors_equal (C := GradedVec k I)
  apply Units.ext
  have eq : (P.leftWeight N.unit : k) • lineOne (k := k) N.unit =
      (P.rightWeight N.unit : k) • lineOne (k := k) N.unit := by
    rw [P.leftWeight_smul,P.rightWeight_smul,h]
  simpa using congrArg (lineCoord N.unit) eq

/-- Correct both unit constraints and leave all other vertices unchanged. -/
def unitCorrection (a b _ : I) : kˣ :=
  if a = N.unit then P.leftWeight b else if b = N.unit then P.rightWeight a else 1

@[simp] theorem unitCorrection_left (b : I) : P.unitCorrection N.unit b b = P.leftWeight b := by
  simp [unitCorrection]

@[simp] theorem unitCorrection_right (a : I) : P.unitCorrection a N.unit a = P.rightWeight a := by
  by_cases h : a = N.unit <;> simp [unitCorrection,h,P.weight_unit]

/-- The same equivalence and simple labels, with standard unit channels. -/
def normalized : N.Presentation k C := P.rebase P.unitCorrection

theorem normalized_left (a : I) :
    component (P.normalized.leftUnitor (L a)).hom a
      (N.pure _ _ N.unit a a N.unitSlot (lineOne N.unit) (lineOne a)) = lineOne a := by
  rw [normalized,rebase_left,component_comp,gaugeMap_pure,map_smul,← P.leftWeight_smul]
  simp [smul_smul]

theorem normalized_right (a : I) :
    component (P.normalized.rightUnitor (L a)).hom a
      (N.pure _ _ a N.unit a N.unitSlot (lineOne a) (lineOne N.unit)) = lineOne a := by
  rw [normalized,rebase_right,component_comp,gaugeMap_pure,map_smul,← P.rightWeight_smul]
  simp [smul_smul]

end Presentation
end CatLib.FusionMultiplicity.Rules
