/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Coefficient comparison adapted for CatLib from quantum-topology 4934c65,
GroupCohomology/CircleUnits.lean.
-/
module

public import CatLib.GroupTheory.CohomologyCard
public import CatLib.GroupTheory.CircleAssociator
public import CatLib.GroupTheory.UnitaryMultiplierGauge

/-! # Positive cohomology with circle coefficients

The phase map retracts the inclusion of the unit circle into the nonzero
complex numbers. The complementary summand is the logarithm of the modulus
with values in the reals. Its positive cohomology vanishes for finite groups.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MultiplierGauge
set_option backward.isDefEq.respectTransparency false
universe u

/-- The phase with values in the unit circle. -/
def circlePhase : ℂˣ →* Circle :=
  MonoidHom.mk' (fun z => ⟨(phase z : ℂ),mem_sphere_zero_iff_norm.mpr (norm_phase z)⟩)
    fun x y => Circle.ext (congrArg Units.val (map_mul phase x y))

@[simp] theorem circlePhase_toUnits (z : Circle) : circlePhase (Circle.toUnits z) = z := by
  apply Circle.ext
  change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

/-- For arbitrary groups the circle inclusion detects vanishing of unitary
associator classes in both directions. -/
theorem IsUnitaryAssociator.circle_class_eq_zero_iff {K : Type} [Group K]
    {ω : K → K → K → ℂˣ} (a : IsUnitaryAssociator ω) (h : IsAssociatorCocycle ω) :
    (a.circleCocycle h).cohomologyClass = 0 ↔ h.cohomologyClass = 0 := by
  refine ⟨fun e => by_contra fun ne => a.circle_class_ne_zero h ne e, fun e => ?_⟩
  have p (x y z : K) : circlePhase (ω x y z) = a.circle x y z := by
    rw [← a.toUnits_circle x y z, circlePhase_toUnits]
  simpa only [p] using h.map_class_eq_zero circlePhase e

namespace CircleCohomology

def logMap : Additive ℂˣ →+ ℝ :=
  AddMonoidHom.mk' (fun z => logModulus z.toMul) fun z w => logModulus_mul z.toMul w.toMul

def expMap : ℝ →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun t => Additive.ofMul (positiveUnit t)) fun s t => by
    apply Additive.toMul.injective
    exact Units.ext (by simp [positiveUnit,Real.exp_add])

variable (G : Type u) [Group G]

/-- Change of trivial coefficients along a map of additive groups. -/
def coefficientsMap {V W : Type} [AddCommGroup V] [AddCommGroup W] (f : V →+ W) :
    Rep.trivial (ULift.{u} ℤ) G (ULift.{u} V) ⟶ Rep.trivial (ULift.{u} ℤ) G (ULift.{u} W) :=
  Rep.ofHom {
    toFun := fun x => ULift.up (f x.down)
    map_add' := fun x y => ULift.ext (map_add f x.down y.down)
    map_smul' := fun c x => ULift.ext (map_zsmul f c.down x.down)
    isIntertwining' := fun _ => rfl }

/-- The actual inclusion of coefficients into the complex units. -/
def inclusion := coefficientsMap G Circle.toUnits.toAdditive

/-- The retraction is given on coefficients by taking the phase. -/
def retraction := coefficientsMap G circlePhase.toAdditive

theorem inclusion_retraction : inclusion G ≫ retraction G = 𝟙 _ := by
  ext x
  exact congrArg Subtype.val (circlePhase_toUnits x.down.toMul)

theorem retraction_inclusion :
    retraction G ≫ inclusion G + coefficientsMap G logMap ≫ coefficientsMap G expMap = 𝟙 _ := by
  ext z
  change (z.down.toMul : ℂ) / (‖(z.down.toMul : ℂ)‖ : ℂ) *
    (Real.exp (logModulus z.down.toMul) : ℂ) = (z.down.toMul : ℂ)
  rw [logModulus, Real.exp_log (norm_pos_iff.mpr z.down.toMul.ne_zero),
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.down.toMul.ne_zero))]

variable [Finite G]

theorem real_isZero (n : ℕ) :
    Limits.IsZero (groupCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℝ)) (n+1)) := by
  let d : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => (Nat.card G : ℝ)⁻¹ * x) (mul_add _)
  apply cohomology_isZero_of_card_smul _ (coefficientsMap G d)
  intro x
  apply ULift.ext
  change (Nat.card G : ℝ)⁻¹ * (Nat.card G • x.down) = x.down
  rw [nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast Nat.card_pos.ne')]

/-- For a finite group, the inclusion U(1) → ℂˣ induces an isomorphism
on cohomology in every positive degree. -/
def iso (n : ℕ) :
    groupCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} (Additive Circle))) (n+1) ≅
      groupCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} (Additive ℂˣ))) (n+1) := by
  let F := groupCohomology.functor (ULift.{u} ℤ) G (n+1)
  refine ⟨F.map (inclusion G), F.map (retraction G), ?_, ?_⟩
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map (inclusion_retraction G)).trans (F.map_id _))
  · have h := congrArg F.map (retraction_inclusion G)
    have hz : F.map (coefficientsMap G expMap) = 0 := (real_isZero G n).eq_of_src _ _
    rw [F.map_add, F.map_comp, F.map_comp, hz, Limits.comp_zero, add_zero, CategoryTheory.Functor.map_id] at h
    exact h

end CircleCohomology
end CatLib
