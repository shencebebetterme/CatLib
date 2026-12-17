/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.PositiveTransport
public import CatLib.Modular.AlgebraicGaussSums
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction

/-! # Transport of the exceptional modular data

The vacuum column is strictly positive, so the given center has the
positive ribbon. Transport to a Morita partner uses a positive spherical
pivot on that partner. Within the twist-one sector the seven dimensions
are distinct, so the multiplicities of the induced unit are independent
of how the equivalence of centers was chosen.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
attribute [local instance] centerRigid fusionCategory_center

theorem first_positive (i : Fin 29) : 0 < scaledS i 0 := by
  have bound : φ < 13 / 8 := by
    by_contra! h
    nlinarith [Real.goldenRatio_sq]
  have keys : ∀ j : Fin 29,
      let a := (scaledSKey j 0).1
      let b := (scaledSKey j 0).2
      (0 ≤ b ∧ 0 ≤ a + b ∧ (0 < b ∨ 0 < a)) ∨ (b < 0 ∧ 0 ≤ 8*a + 13*b) := by decide +kernel
  let a := (scaledSKey i 0).1
  let b := (scaledSKey i 0).2
  change 0 < (a : ℝ) + b * φ
  rcases keys i with ⟨pos,lt,one⟩ | ⟨neg,le⟩
  · have hp : (0 : ℝ) ≤ b := by exact_mod_cast (show 0 ≤ b from pos)
    have hl : (0 : ℝ) ≤ a + (b : ℝ) := by exact_mod_cast (show 0 ≤ a + b from lt)
    rcases (show 0 < b ∨ 0 < a from one) with g | g
    · have : (0 : ℝ) < b := by exact_mod_cast g
      nlinarith [Real.one_lt_goldenRatio]
    · have : (0 : ℝ) < a := by exact_mod_cast g
      nlinarith [Real.one_lt_goldenRatio]
  · have hn : (b : ℝ) < 0 := by exact_mod_cast (show b < 0 from neg)
    have he : (0 : ℝ) ≤ 8*a + 13*(b : ℝ) := by exact_mod_cast (show 0 ≤ 8*a + 13*b from le)
    nlinarith

theorem first_injective {i j : Fin 29} (hi : twistExponent i = 0)
    (hj : twistExponent j = 0) (h : scaledS i 0 = scaledS j 0) : i = j := by
  have key := GoldenRatio.coeff h
  exact (show ∀ a b : Fin 29, twistExponent a = 0 → twistExponent b = 0 →
    scaledSKey a 0 = scaledSKey b 0 → a = b by decide +kernel) i j hi hj (Prod.ext key.1 key.2)

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    (h : HeckeCenter C)
local notation "R" => ribbonCenterOfSpherical ℂ h.p h.spherical

/-- The vacuum column determines all central dimensions. -/
theorem first (i : Fin 29) :
    ribbonSimpleDimension R (h.e i) = ((scaledS i 0 / scaledS 0 0 : ℝ) : ℂ) := by
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ C
  let d := ∑ a : SimpleClass C, pivotalDimension ℂ h.p a.rep ^ 2
  have eq (j) : 60 * (ribbonSimpleDimension R (h.e j) / d) = (scaledS j 0 : ℂ) := by
    have a := h.entries j 0
    rw [show twistOne 0 = 0 from rfl, h.unit] at a
    change 60 * ((R).sMatrix ℂ (h.e j) (fusionUnitClass ℂ) / d) = _ at a
    rw [sMatrix_swap, ModularDimension.sMatrix_vacuum,
      ribbonTrace_id_eq_ribbonSimpleDimension] at a
    exact a
  have zero := eq 0
  have one : ribbonSimpleDimension R (fusionUnitClass ℂ) = 1 :=
    ribbonDimension_vacuum_over (C := Center C) ℂ R
  rw [h.unit, one] at zero
  rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast (first_positive 0).ne'),
    ← eq i, ← zero]
  generalize ribbonSimpleDimension R (h.e i) = x
  generalize d = y
  ring

abbrev Positive (p : PivotalStructure C) (hp : p.IsSpherical) : Prop :=
  letI := FusionCategory.center ℂ C
  letI := BraidedFusionCategory.ofExisting ℂ (Center C)
  PositiveRibbon (ribbonCenterOfSpherical ℂ p hp)

theorem positive : Positive h.p h.spherical := by
  let := FusionCategory.center ℂ C
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  apply (positiveRibbon_iff R).mpr
  intro j
  obtain ⟨i,rfl⟩ := h.e.surjective j
  exact ⟨_, div_pos (first_positive i) (first_positive 0), h.first i⟩

theorem pseudoUnitary (s : HeckeCenter C) : IsPseudoUnitary C := by
  let := FusionCategory.center ℂ C
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  exact (pseudoUnitary_center_iff C).mp (pseudoUnitary_iff_positiveRibbon.mpr ⟨_,s.positive⟩)

variable (E : LinearBraidedEquivalence ℂ (Center C) (Center D))

/-- Transport along any linear braided equivalence of centers. -/
theorem exists_transport :
    ∃ s : HeckeCenter D, ∀ i, s.e i = SimpleClass.mapEquivalence E.equiv.functor (h.e i) := by
  let := FusionCategory.center ℂ C
  let := FusionCategory.center ℂ D
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  let := BraidedFusionCategory.ofExisting ℂ (Center D)
  obtain ⟨q,hq,pos⟩ := exists_positive_center_pivot (pseudoUnitary_of_centers E h.pseudoUnitary)
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  let t := ribbonCenterOfSpherical ℂ q hq
  let e := h.e.trans (SimpleClass.equivOfEquivalence E.equiv)
  have hr : PositiveRibbon R := h.positive
  have unit : e 0 = fusionUnitClass ℂ := by
    let g : (e 0).rep ≅ (fusionUnitClass (C := Center D) ℂ).rep :=
      SimpleClass.mapRepIso E.equiv.functor (h.e 0) ≪≫
      E.equiv.functor.mapIso (eqToIso (congrArg SimpleClass.rep h.unit) ≪≫
        fusionUnitClassRepIso ℂ) ≪≫ (Functor.Monoidal.εIso E.equiv.functor).symm ≪≫
        (fusionUnitClassRepIso ℂ).symm
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨g⟩
  refine ⟨⟨q,hq,e,unit,h.z,h.prim,h.emb,?_,?_⟩,fun i => rfl⟩
  · intro i j
    refine Eq.trans ?_ (h.entries i j)
    apply congrArg (60 * ·)
    exact congrArg₂ (· / ·) (hr.sMatrix_map pos E (h.e i) (h.e (twistOne j)))
      (spherical_sum_eq_of_centers E h.p q h.spherical hq).symm
  · intro i
    exact (hr.twist_map pos E (h.e i)).trans (h.twists i)

end CatLib.MoritaClassification.HeckeCenter
