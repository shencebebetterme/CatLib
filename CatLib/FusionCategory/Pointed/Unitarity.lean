/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:35:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PointedEquivalence
public import CatLib.FusionCategory.GoodReduction.Existence
public import CatLib.FusionCategory.GoodReduction.PointedLabels
public import CatLib.FusionCategory.FusionMultiplicity.Unitary
public import CatLib.FusionCategory.Pointed.Classification
public import CatLib.FusionCategory.Resize
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence
public import CatLib.GroupTheory.UnitaryAssociator

/-!
# Hilbert models for pointed fusion categories

Every nonzero fusion channel of a pointed category has a single slot.
A normalized two-cochain with unitary coboundary correction therefore
gives vertex weights for a Hilbert presentation. The argument applies
to arbitrary finite groups and does not require a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

namespace FusionMultiplicity.Rules.PointedSlots
variable {I M G : Type} [DecidableEq I] [DecidableEq M] [Fintype I] [Fintype M]
    [Group G] {N : Rules I M} (s : PointedSlots N G) (A : N.Recoupling ℂ)

/-- A scalar associator of norm one has adjoint equal to the inverse
recoupling coefficient, with the reciprocal change of basis. -/
private theorem weighted_adjoint {r f g : ℂ} (inv : f * g = 1) (h : ‖r * f‖ = 1) :
    star (r * f) = r⁻¹ * g := by
  rw [Complex.star_def, ← Complex.inv_eq_conj h, mul_inv, inv_eq_of_mul_eq_one_right inv]

/-- The ordinary group coboundary is the inverse of the change of
length along the two possible paths through a triple tensor product. -/
private theorem gauge_ratio {ω η : G → G → G → ℂˣ} {j : G → G → ℂˣ}
    (h : IsAssociatorGauge ω η j) (a b c : G) (k : ℂˣ) :
    ((↑(k * j a b) : ℂ) * ↑(k * j (a*b) c)) /
      ((↑(k * j b c) : ℂ) * ↑(k * j a (b*c))) * ↑(ω a b c) = ↑(η a b c) := by
  rw [h,associatorCoboundary]
  simp only [Units.val_mul,Units.val_div_eq_div_val]
  field_simp

include s in
/-- The one-dimensional recoupling coefficients can all be made
unitary by a single choice of vertex weights. -/
theorem unitaryModel [Fintype G] : Nonempty (GradedHilbert.UnitaryModel A.Space) := by
  have n := s.normalized A
  obtain ⟨η,_,m,u,j,h⟩ := (s.cocycle A).exists_unitary n
  let w (x y _ : I) := (j 1 1)⁻¹ * j (s.label.symm x) (s.label.symm y)
  have one : s.label.symm N.unit = 1 := s.label.symm_apply_eq.mpr s.label_one.symm
  refine ⟨Hilbert.ofWeightedRecoupling w A ?_ ?_ ?_⟩
  · intro i
    simpa [w,one,m.left,n.left] using (h.left_unit (s.label.symm i)).symm
  · intro i
    simpa [w,one,m.right,n.right] using (h.right_unit (s.label.symm i)).symm
  · intro x y z d p q
    by_cases valid : N.leftValid x y z d p ∧ N.rightValid x y z d q
    · obtain ⟨a,rfl⟩ := s.label.surjective x
      obtain ⟨b,rfl⟩ := s.label.surjective y
      obtain ⟨c,rfl⟩ := s.label.surjective z
      obtain ⟨rfl,rfl⟩ := s.left_unique a b c valid.1
      obtain rfl := s.right_unique a b c valid.2
      apply weighted_adjoint (s.coeff_mul_inverse A a b c)
      have ratio := gauge_ratio h a b c (j 1 1)⁻¹
      rw [associator_val] at ratio
      simpa only [Hilbert.pathRatio, w, left, right, Equiv.symm_apply_apply] using
        (congrArg norm ratio).trans (u a b c)
    · have f := not_ne_iff.mp (mt (A.supportF x y z d p q) valid)
      have g := not_ne_iff.mp (mt (A.supportG x y z d p q) valid)
      simp [f,g]

end FusionMultiplicity.Rules.PointedSlots

/-- Every complex pointed fusion category, in any pair of object and
morphism universes, admits a linear tensor model on graded Hilbert spaces. -/
theorem PointedFusionCategory.unitaryModel (C : Type*) [Category* C]
    [p : PointedFusionCategory ℂ C] : Nonempty (GradedHilbert.UnitaryModel C) := by
  obtain ⟨D,cat,fc,R,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let := PointedFusionCategory.ofExisting ℂ D ((pointed_iff_of_monoidal_equivalence R).mp p.pointed)
  obtain ⟨G,group,finite,ω,h,F,l,⟨tensor⟩⟩ :=
    PointedFusionCategory.exists_twistedGradedEquivalence (C := D) ℂ
  let := Fintype.ofFinite G
  let := F.inverseMonoidal
  let := R.inverseMonoidal
  let P := FusionCategory.recouplingPresentation ℂ D
  let := P.linear
  let := P.monoidal
  let := P.equiv.functor.additive_of_preserves_binary_products
  let : R.symm.functor.Additive := R.inverse.additive_of_preserves_binary_products
  let : R.symm.functor.Linear ℂ := CategoryTheory.Equivalence.inverseLinear ℂ R
  let : (P.equiv.trans F.symm).functor.Linear ℂ :=
    inferInstanceAs ((P.equiv.functor ⋙ F.inverse).Linear ℂ)
  let s := Rules.PointedSlots.ofEquivalence (A := P.form.data) (P.equiv.trans F.symm)
  obtain ⟨U⟩ := s.unitaryModel P.form.data
  exact ⟨(U.postcompose P.equiv).postcompose R.symm⟩

end CatLib
