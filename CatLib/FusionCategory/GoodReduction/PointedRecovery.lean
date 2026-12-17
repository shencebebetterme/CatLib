/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:19:34 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PointedVertices
public import CatLib.FusionCategory.GoodReduction.PointedLabels
public import CatLib.FusionCategory.FusionMultiplicity.VertexTransport
public import CatLib.GroupTheory.AssociatorCoboundary

/-! # Recovering the pointed cocycle from a special fiber

Transport the unique vertex of each product to the homogeneous lines
of the twisted category. Its scalar measures the change of basis.
Transport of the two trees then gives the gauge equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.PointedSlots
open CategoryTheory MonoidalCategory TwistedGradedVec CatLib.Recoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I M G k : Type} [DecidableEq I] [DecidableEq M] [Fintype I] [Fintype M]
    [Group G] [Field k] {N : Rules I M} {A : N.Recoupling k}
    {ω : G → G → G → kˣ} {hω : IsAssociatorCocycle ω}
    (e : A.Space ≌ TwistedGradedVec ω hω) [e.functor.Monoidal] [e.functor.Linear k]

local notation "L" => basicLine hω

section
variable (s : PointedSlots N G) (i : ∀ a : G, e.functor.obj (s.simpleLine A a) ≅ basicLine hω a)

omit [e.functor.Linear k] in
theorem vertex_scalar (a b : G) :
    ∃ u : kˣ, mapVertex e.functor (i a) (i b) (i (a*b)) (s.vertex A a b rfl) =
      (u : k) • lineVertex hω a b rfl := by
  classical
  let := e.functor.additive_of_preserves_binary_products
  have hr : Module.finrank k (L (a*b) ⟶ L a ⊗ L b) = 1 :=
    (line_multiplicity (hω := hω) a b (a*b)).trans (ite_eq_left rfl)
  obtain ⟨u,hu⟩ := (finrank_eq_one_iff_of_nonzero' _ (lineVertex_ne_zero hω a b rfl)).mp hr
    (mapVertex e.functor (i a) (i b) (i (a*b)) (s.vertex A a b rfl))
  have hn : u ≠ 0 := by
    intro h
    rw [h,zero_smul] at hu
    exact mapVertex_ne_zero e.functor (i a) (i b) (i (a*b)) (s.vertex_ne_zero A a b rfl) hu.symm
  exact ⟨Units.mk0 u hn,hu.symm⟩

private theorem right_ne_zero (a b c : G) :
    lineVertex hω a (b*c) (mul_assoc a b c).symm ≫ L a ◁ lineVertex hω b c rfl ≠ 0 := by
  have := lineVertex_isIso hω b c rfl
  simpa only [ne_eq, Limits.comp_eq_zero_iff_of_mono] using
    lineVertex_ne_zero hω a (b*c) (mul_assoc a b c).symm

include i in
theorem recover_gauge : AssociatorCohomologous ω (s.associator A) := by
  let := e.functor.additive_of_preserves_binary_products
  choose u hu using vertex_scalar e s i
  have factor (a b : G) {d : G} (p : a*b = d) :
      mapVertex e.functor (i a) (i b) (i d) (s.vertex A a b p) =
        (u a b : k) • lineVertex hω a b p := by
    subst d
    exact hu a b
  refine ⟨u,fun a b c => ?_⟩
  have h := congrArg (mapTree e.functor (i a) (i b) (i c) (i (a*b*c))) (s.vertex_assoc A a b c)
  have linear {Y : A.Space} (x : k) (f : Y ⟶ s.simpleLine A a ⊗ s.simpleLine A b ⊗ s.simpleLine A c)
      {Y' : TwistedGradedVec ω hω} (j : e.functor.obj Y ≅ Y') :
      mapTree e.functor (i a) (i b) (i c) j (x • f) =
        x • mapTree e.functor (i a) (i b) (i c) j f := by
    simp only [mapTree, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  have left := mapTree_left e.functor (i a) (i b) (i c) (i (a*b*c)) (i (a*b))
    (s.vertex A (a*b) c rfl) (s.vertex A a b rfl)
  have right := mapTree_right e.functor (i a) (i b) (i c) (i (a*b*c)) (i (b*c))
    (s.vertex A a (b*c) (mul_assoc a b c).symm) (s.vertex A b c rfl)
  rw [left,linear,right] at h
  simp only [factor, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, smul_smul, lineVertex_assoc] at h
  rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq']
  apply Units.ext
  apply smul_left_injective k (right_ne_zero (hω := hω) a b c)
  simpa only [Units.val_mul,associator_val,mul_assoc,mul_left_comm,mul_comm] using h

end

theorem recover : AssociatorCohomologous ω ((ofEquivalence e).associator A) :=
  recover_gauge e _ (degreeIso e)

end CatLib.FusionMultiplicity.Rules.PointedSlots
