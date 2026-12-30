/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:27:38 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.FieldKernel

/-!
# Equality via relative centers

A class is zero exactly when its model is a single relative center.
Equal classes therefore admit a common stabilization by relative centers.
The comparison uses the full centralizer of the second category inside
the product of the first one with a split relative center.

This realizes the relation of quantum-topology 4934c65, R0765, copyright
2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
universe u

section
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}

/-- No nontrivial connected étale algebra fits in a slightly degenerate
category of dimension less than four. -/
theorem anisotropic_of_lt_four (d : fusionGlobalFPDim (C:=X.C) k < 4) :
    IsCompletelyAnisotropic k X.C := by
  intro A m h
  by_contra n
  have t := two_le_fusionFPDim_of_nontrivial_algebra k A h.not_isZero n
  have e := (eq_div_iff (by positivity : fusionFPDim k A ^ 2 ≠ 0)).mp (condensation_dim X A h)
  have l := one_le_fusionGlobalFPDim k (X.condense A h).C
  have q := mul_le_mul_of_nonneg_left (show 4 ≤ fusionFPDim k A ^ 2 by nlinarith)
    (zero_le_one.trans l)
  rw [e] at q
  linarith

/-- A witness of triviality with a single relative Drinfeld center. -/
def IsRelativeCenter (X : Model k) : Prop :=
  ∃ (B : Type (u+1)) (_ : Category.{u} B) (_ : FusionCategory k B) (T : Over k B),
    Nonempty (LinearBraidedEquivalence k X.C T.center.C)

/-- Realize the original super-Witt model as a relative center on the
specified base of a minimal central extension. -/
theorem relativeCenter_of_minimal {U : Witt.Model k} (j : LinearBraidedEmbedding k X.C U.C)
    (h : IsMinimalExtension X U j)
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    (e : LinearBraidedEquivalence k U.C (Center B)) :
    ∃ T : Over k B, Nonempty (LinearBraidedEquivalence k X.C T.center.C) := by
  let := FusionCategory.center k B
  let := BraidedFusionCategory.ofExisting k (Center B)
  let J := j.trans { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
  let ff := TensorFunctor.fullyFaithfulOfAnisotropic k (X.base.F ⋙ J.F)
    (anisotropic_of_lt_four (X:=sVec k) ((SVec.globalFPDim k).trans_lt (by norm_num)))
  let T := relativeOver X J ff
  let a := relativeEmbedding X J ff
  have dim : fusionGlobalFPDim (C:=X.C) k = fusionGlobalFPDim (C:=T.center.C) k := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    exact ((isMinimalExtension_iff j).mp h).trans
      ((fusionGlobalFPDim_equivalence k e.equiv).trans
        ((globalFPDim_center_of_fusion k (C:=B)).trans T.center_fpDim.symm))
  let := FusionImage.isEquivalence_of_globalFPDim k a.j.F a.j.ff dim
  exact ⟨T,⟨{
    equiv := a.j.F.asEquivalence, braided := a.j.braided
    additive := a.j.additive, linear := a.j.linear }⟩⟩

/-- The relative center is recovered from a minimal extension which
is a Drinfeld center. -/
theorem isRelativeCenter_of_minimal {U : Witt.Model k} (j : LinearBraidedEmbedding k X.C U.C)
    (h : IsMinimalExtension X U j) (z : Witt.IsCenter U) : IsRelativeCenter X := by
  obtain ⟨B,c,f,⟨e⟩⟩ := z
  exact ⟨B,c,f,relativeCenter_of_minimal j h e⟩

theorem IsRelativeCenter.zero (z : IsRelativeCenter X) : classOf X = 0 := by
  obtain ⟨B,c,f,T,⟨e⟩⟩ := z
  exact (of_equivalence (X:=X) (Y:=T.center) e).trans (center_zero T)

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Model k)

/-- A slightly degenerate category is super-Witt trivial precisely when
one of its minimal extensions is a Drinfeld center. -/
theorem class_eq_zero_iff_centerExtension :
    classOf X = 0 ↔ ∃ (U : Witt.Model k) (j : LinearBraidedEmbedding k X.C U.C),
      IsMinimalExtension X U j ∧ Witt.IsCenter U := by
  simp only [← Witt.class_eq_zero_iff_isCenter, ← baseChange_eq_classOf_iff_over,
    map_zero, eq_comm (a := classOf X)]

theorem class_eq_zero_iff_isRelativeCenter : classOf X = 0 ↔ IsRelativeCenter X := by
  refine ⟨fun h => ?_, IsRelativeCenter.zero⟩
  obtain ⟨U,j,hj,z⟩ := (class_eq_zero_iff_centerExtension X).mp h
  exact isRelativeCenter_of_minimal j hj z

end CatLib.SuperWitt
