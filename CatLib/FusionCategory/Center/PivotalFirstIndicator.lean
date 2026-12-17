/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:34:26 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalRestriction
public import CatLib.FusionCategory.Center.PivotalTwistTrace
public import CatLib.FusionCategory.Center.InductionPairedDimension
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # First inverse twist moment of central induction

For either pivotal dimension, the trace of the inverse twist on the induction
of a simple vanishes away from the unit. At the unit it equals the paired
global dimension. This calculation works over any algebraically closed field
for which the center is fusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]

/-- If `Hom(𝟙, V) = 0`, closing the Drinfeld map on `I(V)` gives zero. -/
theorem induction_drinfeld_dimension_zero (V : C) (hz : ∀ f : 𝟙_ C ⟶ V, f = 0) :
    quantumDimension k (centerDrinfeld (centralInductionObj k V)) = 0 := by
  let W := fun i : SimpleClass C => (i.rep ⊗ V) ⊗ i.repᘁ
  unfold quantumDimension
  rw [induction_drinfeld_trace_sum, Finset.sum_eq_zero, map_zero]
  intro i _
  exact End.ext ((centerDrinfeld_block (centralInductionObj k V) (biproduct.ι W i)
    (biproduct.π W i)).trans (induction_diagonal_zero k V hz i))

/-- On the induction of a simple `i`, the closed Drinfeld map computes
`δ(i, 𝟙) * dim(C)` for any choice of simple bidual comparisons. -/
theorem induction_drinfeld_dimension_simple
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C) :
    quantumDimension k (centerDrinfeld (centralInductionObj k i.rep)) =
      if i = fusionUnitClass k then categoricalDimOfIso k s else 0 := by
  split
  · subst i
    let e := (inductionAdjunction (C := C) k).1.mapIso (fusionUnitClassRepIso k)
    rw [← induction_unit_drinfeld_dimension]
    apply quantumDimension_conjugate k ((Center.forget C).mapIso e)
    rw [← centerDrinfeldIso_underlying, ← centerDrinfeldIso_underlying]
    have h := congrArg Center.Hom.f (drinfeldIso_natural e.hom)
    rw [Center.comp_f, Center.comp_f, centerDoubleDual_map] at h
    exact h
  · rename_i hi
    apply induction_drinfeld_dimension_zero
    intro f
    by_contra hf
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    have : IsIso f := (isIso_iff_nonzero f).mpr hf
    exact hi (by simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩)

variable [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))]

/-- Write `mᵢₓ = [U(X) : i] = [I(i) : X]`. Then
`∑ X, mᵢₓ * (θₓ⁻¹ * dₓ) = δ(i, 𝟙) * dim(C)` for either choice of `d`. -/
theorem induction_inverseTwist_side (p : PivotalStructure C) (a : PivotalSide)
    (i : SimpleClass C) :
    (∑ b : SimpleClass (Center C), (restrictionCoeff k (Center.forget C) i b : k) *
      ((balancedTwistScalar k (centerBraidingTwist p) b)⁻¹ * a.dim k p b.rep.1)) =
      if i = fusionUnitClass k then categoricalDimOfIso k (fun j => p.iso.app j.rep) else 0 := by
  let m (b : SimpleClass (Center C)) : k := restrictionCoeff k (Center.forget C) i b
  let t (b : SimpleClass (Center C)) := (balancedTwistScalar k (centerBraidingTwist p) b)⁻¹
  let D := categoricalDimOfIso k (fun j : SimpleClass C => p.iso.app j.rep)
  have left : (∑ b, m b * (t b * pivotalDimension k p b.rep.1)) =
      if i = fusionUnitClass k then D else 0 := by
    have adj (b : SimpleClass (Center C)) :
        Module.finrank k (b.rep ⟶ centralInductionObj k i.rep) =
          restrictionCoeff k (Center.forget C) i b :=
      adjoint_multiplicity k (inductionAdjunction k).2 i b
    have h := (induction_inverseTwist_sum k p i.rep).trans
      (induction_drinfeld_dimension_simple k (fun j => p.iso.app j.rep) i)
    simp_rw [adj] at h
    exact h
  cases a
  · exact left
  · calc
      _ = pivotalSlope k p i * ∑ b, m b * (t b * pivotalDimension k p b.rep.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        change m b * (t b * pivotalDimension k p (b.rep.1ᘁ : C)) = _
        by_cases h : restrictionCoeff k (Center.forget C) i b = 0
        · simp [m, h]
        obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero h)
        rw [pivotalDimension_dual_restriction k p b.rep i hf]
        ac_rfl
      _ = _ := by
        rw [left]
        split
        · subst i
          have hu : pivotalSlope k p (fusionUnitClass k) = 1 := by
            change PivotalSide.right.dim k p (fusionUnitClass k).rep /
              PivotalSide.left.dim k p (fusionUnitClass k).rep = 1
            rw [PivotalSide.dim_unit, PivotalSide.dim_unit, div_one]
          rw [hu, one_mul]
        · exact mul_zero _

/-- Summing the first inverse twist moment with the other pivotal dimension gives
`∑ X, dᵃ(X) * dᵇ(X) * θₓ⁻¹ = dim(C)`. The sides are independent. -/
theorem pivotal_center_negativeGaussSum (p : PivotalStructure C) (a b : PivotalSide) :
    ∑ X : SimpleClass (Center C), a.dim k p X.rep.1 * b.dim k p X.rep.1 *
      (balancedTwistScalar k (centerBraidingTwist p) X)⁻¹ =
        categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) := by
  calc
    _ = ∑ i : SimpleClass C, a.dim k p i.rep *
        ∑ X : SimpleClass (Center C), (restrictionCoeff k (Center.forget C) i X : k) *
          ((balancedTwistScalar k (centerBraidingTwist p) X)⁻¹ * b.dim k p X.rep.1) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [a.dim_sum_simples k p, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold restrictionCoeff
      dsimp only [Center.forget]
      ac_rfl
    _ = _ := by
      simp_rw [induction_inverseTwist_side, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), PivotalSide.dim_unit, one_mul]

end CatLib.FusionCenter
