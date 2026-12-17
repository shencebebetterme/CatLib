/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.DimensionComparison
public import CatLib.FusionCategory.Center.FirstIndicator
public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension
public import CatLib.TensorCategory.Ribbon.TwistConjugation
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # The first twist trace of central induction in every rank

In a spherical complex fusion category, the simple dimensions are real.
Consequently the two first moments are complex conjugates. The positive
moment of induction vanishes away from the unit and gives the global
spherical dimension at the unit.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib.FusionCenter
open scoped ComplexConjugate
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every spherical categorical dimension over the complex numbers is real. -/
theorem sphericalDimension_real (p : PivotalStructure C) (h : p.IsSpherical) (X : C) :
    conj (pivotalDimension ℂ p X) = pivotalDimension ℂ p X := by
  have real (i : SimpleClass C) : conj (pivotalDimension ℂ p i.rep) = pivotalDimension ℂ p i.rep := by
    let := simple_rightDual ℂ i.rep
    let e := SimpleClass.repOfIso (i.repᘁ : C)
    exact (pivotalDimension_dual_conj p i).symm.trans
      ((congrArg _ (pivotalDimension_iso p e)).trans (congrArg _ (h i.rep).symm))
  rw [pivotalDimension_sum_simples ℂ p X, map_sum]
  simp only [map_mul, map_natCast, real]

section Ribbon
variable [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
  (p : PivotalStructure C) (h : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)

include h ht in
/-- For a spherical pivot, complex conjugation exchanges the two twist moments
in the Drinfeld center in every rank. -/
theorem sphericalCenter_conj_twistTrace (Z : Center C) :
    conj (ribbonTrace ℂ r Z (r.θ.hom.app Z)) = ribbonTrace ℂ r Z (r.θ.inv.app Z) := by
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  apply conj_twistTrace_of_real_dimensions r (Vafa.simpleTwist_isOfFinOrder ℂ r) _ Z
  intro i
  rw [centerDimension_eq_pivotalDimension p r ht]
  exact sphericalDimension_real p h _

include h ht in
/-- The first twist moment vanishes on induction from every object whose
decomposition has no copy of the unit. -/
theorem induction_twistTrace_zero_of_hom_zero (V : C) (hz : ∀ f : 𝟙_ C ⟶ V, f = 0) :
    r.trace (r.θ.hom.app (centralInductionObj ℂ V)) = 0 := by
  let e := (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm
  let Z := centralInductionObj ℂ V
  have inv : ribbonTrace ℂ r Z (r.θ.inv.app Z) = 0 :=
    (congrArg e (induction_inverseTrace_zero_of_hom_zero ℂ p r ht V hz)).trans (map_zero e)
  have pos : ribbonTrace ℂ r Z (r.θ.hom.app Z) = 0 :=
    (starRingEnd ℂ).injective (((sphericalCenter_conj_twistTrace p h r ht Z).trans inv).trans (map_zero _).symm)
  exact e.injective (pos.trans (map_zero e).symm)

include h ht in
/-- At the tensor unit the first twist moment of induction is the global
dimension, the sum of the squares of the simple spherical dimensions. -/
theorem induction_twistTrace_unit :
    let Z := centralInductionObj ℂ (𝟙_ C)
    ribbonTrace ℂ r Z (r.θ.hom.app Z) = ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
  intro Z
  have e : r.θ.hom.app Z = 𝟙 Z := twist_induced_unit p _ ht (inductionAdjunction (C := C) ℂ).2
  rw [e, centerDimension_eq_pivotalDimension p r ht]
  change pivotalDimension ℂ p (⨁ fun i : SimpleClass C => (i.rep ⊗ 𝟙_ C) ⊗ i.repᘁ) = _
  rw [pivotalDimension_biproduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [pivotalDimension_tensor, pivotalDimension_tensor, pivotalDimension_unit, mul_one, pow_two]
  exact congrArg (_ * ·) (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (h i.rep).symm)
end Ribbon

attribute [local instance] centerRigid

/-- The actual ribbon center of a spherical fusion category satisfies the
first-indicator theorem without any additional center or twist assumptions. -/
theorem spherical_induction_firstIndicator (p : PivotalStructure C) (h : p.IsSpherical)
    (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ) :
    let r := ribbonCenterOfSpherical ℂ p h
    r.trace (r.θ.hom.app (centralInductionObj ℂ x.rep)) = 0 := by
  intro r
  let := fusionCategory_center ℂ C
  apply induction_twistTrace_zero_of_hom_zero p h r (centerBraidingTwist_induced p)
  intro f
  by_contra hn
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have : IsIso f := (isIso_iff_nonzero f).mpr hn
  exact hx (by simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩)

end CatLib
