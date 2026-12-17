/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:16:36 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Comultiplication
public import CatLib.TensorCategory.Reconstruction.Evaluation
public import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The counit of the endomorphism bialgebra (EGNO Theorem 5.2.1)

The unit isomorphism identifies the component at the tensor unit with a scalar.
The left and right unit constraints compute the two contractions of the coproduct.
-/

@[expose] public section
noncomputable section

namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k)

section Unit

variable (e : k ≃ₗ[k] F.obj (𝟙_ C))

private theorem unit_smul (r : k) :
    e r = r • e 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

private theorem unit_action (a : End F) (v : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom v =
      e.symm ((a.asHom.app (𝟙_ C)).hom (e 1)) • v := by
  let c := e.symm ((a.asHom.app (𝟙_ C)).hom (e 1))
  change _ = c • v
  obtain ⟨r, rfl⟩ := e.surjective v
  have hu : (a.asHom.app (𝟙_ C)).hom (e 1) = c • e 1 :=
    (e.apply_symm_apply _).symm.trans (unit_smul k F e c)
  rw [unit_smul k F e r, map_smul, hu, smul_comm]

/-- EGNO's scalar `a₁`, obtained by transporting the component at the unit
along a chosen identification of its fiber with the ground field. -/
def counitOfUnit : End F →ₐ[k] k where
  toFun a := e.symm ((a.asHom.app (𝟙_ C)).hom (e 1))
  map_one' := e.symm_apply_apply 1
  map_zero' := map_zero e.symm
  map_add' _ _ := map_add e.symm _ _
  map_mul' a b := by
    change e.symm ((a.asHom.app (𝟙_ C)).hom
      ((b.asHom.app (𝟙_ C)).hom (e 1))) = _
    rw [unit_action k F e a, map_smul, smul_eq_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one (R := k) (A := End F)]
    change e.symm (r • e 1) = r
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one]

/-- The counit is the scalar by which the component at the unit acts. -/
theorem app_unit_of_equiv (a : End F) (v : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom v = counitOfUnit k F e a • v :=
  unit_action k F e a v

/-- Evaluating after the left contraction amounts to inserting the chosen unit vector. -/
theorem eval_counit_left {X : C} (x : F.obj X) (z : End F ⊗[k] End F) :
    endEvaluation F X x ((TensorProduct.lid k (End F))
      (Algebra.TensorProduct.map (counitOfUnit k F e) (AlgHom.id k (End F)) z)) =
    TensorProduct.lid k (F.obj X) (TensorProduct.map e.symm.toLinearMap
      LinearMap.id (TensorProduct.map (endEvaluation F _ (e 1))
        (endEvaluation F X x) z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.lid_tmul,
      map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

/-- Evaluating after the right contraction amounts to inserting the chosen unit vector. -/
theorem eval_counit_right {X : C} (x : F.obj X) (z : End F ⊗[k] End F) :
    endEvaluation F X x ((TensorProduct.rid k (End F))
      (Algebra.TensorProduct.map (AlgHom.id k (End F)) (counitOfUnit k F e) z)) =
    TensorProduct.rid k (F.obj X) (TensorProduct.map LinearMap.id
      e.symm.toLinearMap (TensorProduct.map (endEvaluation F X x)
        (endEvaluation F _ (e 1)) z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.rid_tmul,
      map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

/-- A coproduct with the indicated action on unit vectors satisfies the left counit law. -/
theorem counit_left_of_unit (a : End F) (z : End F ⊗[k] End F)
    (h : ∀ (X : C) (x : F.obj X), TensorProduct.map (endEvaluation F _ (e 1))
      (endEvaluation F X x) z = e 1 ⊗ₜ[k] endEvaluation F X x a) :
    TensorProduct.lid k (End F) ((counitOfUnit k F e).toLinearMap.rTensor (End F) z) = a := by
  refine ext k F fun X x => ?_
  change endEvaluation F X x ((TensorProduct.lid k (End F))
    (Algebra.TensorProduct.map (counitOfUnit k F e) (AlgHom.id k (End F)) z)) = _
  rw [eval_counit_left, h, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, one_smul, LinearMap.id_apply]

/-- A coproduct with the indicated action on unit vectors satisfies the right counit law. -/
theorem counit_right_of_unit (a : End F) (z : End F ⊗[k] End F)
    (h : ∀ (X : C) (x : F.obj X), TensorProduct.map (endEvaluation F X x)
      (endEvaluation F _ (e 1)) z = endEvaluation F X x a ⊗ₜ[k] e 1) :
    TensorProduct.rid k (End F) ((counitOfUnit k F e).toLinearMap.lTensor (End F) z) = a := by
  refine ext k F fun X x => ?_
  change endEvaluation F X x ((TensorProduct.rid k (End F))
    (Algebra.TensorProduct.map (AlgHom.id k (End F)) (counitOfUnit k F e) z)) = _
  rw [eval_counit_right, h, TensorProduct.map_tmul, TensorProduct.rid_tmul,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, one_smul, LinearMap.id_apply]

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

variable (T : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F)

/-- Evaluation of the coproduct at the unit vector in the first factor. -/
theorem comulOfTensorIso_unit_left
    (left_unit_vector : ∀ {X : C} (x : F.obj X),
      (T.hom.app (𝟙_ C, X)).hom (e 1 ⊗ₜ[k] x) = (F.map (λ_ X).inv).hom x)
    (a : End F) {X : C} (x : F.obj X) :
    TensorProduct.map (endEvaluation F _ (e 1)) (endEvaluation F X x)
      (comulOfTensorIso k F T a) = e 1 ⊗ₜ[k] endEvaluation F X x a := by
  have h := congrArg (fun f => ModuleCat.Hom.hom f x) (a.asHom.naturality (λ_ X).inv)
  change (a.asHom.app (𝟙_ C ⊗ X)).hom ((F.map (λ_ X).inv).hom x) =
    (F.map (λ_ X).inv).hom ((a.asHom.app X).hom x) at h
  rw [comulOfTensorIso_apply, left_unit_vector, h, ← left_unit_vector]
  exact (T.app (𝟙_ C, X)).toLinearEquiv.symm_apply_apply _

/-- Evaluation of the coproduct at the unit vector in the second factor. -/
theorem comulOfTensorIso_unit_right
    (right_unit_vector : ∀ {X : C} (x : F.obj X),
      (T.hom.app (X, 𝟙_ C)).hom (x ⊗ₜ[k] e 1) = (F.map (ρ_ X).inv).hom x)
    (a : End F) {X : C} (x : F.obj X) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F _ (e 1))
      (comulOfTensorIso k F T a) = endEvaluation F X x a ⊗ₜ[k] e 1 := by
  have h := congrArg (fun f => ModuleCat.Hom.hom f x) (a.asHom.naturality (ρ_ X).inv)
  change (a.asHom.app (X ⊗ 𝟙_ C)).hom ((F.map (ρ_ X).inv).hom x) =
    (F.map (ρ_ X).inv).hom ((a.asHom.app X).hom x) at h
  rw [comulOfTensorIso_apply, right_unit_vector, h, ← right_unit_vector]
  exact (T.app (X, 𝟙_ C)).toLinearEquiv.symm_apply_apply _

end Unit

variable [F.Monoidal]

/-- The unit map of the monoidal functor, as a linear equivalence. -/
def unitEquiv : k ≃ₗ[k] F.obj (𝟙_ C) :=
  (Functor.Monoidal.εIso F).toLinearEquiv

/-- The counit of the endomorphism bialgebra of a monoidal functor. -/
def counit : End F →ₐ[k] k :=
  counitOfUnit k F (unitEquiv k F)

theorem counit_apply (a : End F) :
    counit k F a = (unitEquiv k F).symm ((a.asHom.app (𝟙_ C)).hom (unitEquiv k F 1)) := rfl

/-- The counit is the scalar by which the component at the unit acts. -/
theorem app_unit (a : End F) (v : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom v = counit k F a • v :=
  app_unit_of_equiv k F (unitEquiv k F) a v

private theorem left_unit_vector {X : C} (x : F.obj X) :
    (Functor.Monoidal.μIso F (𝟙_ C) X).hom.hom (unitEquiv k F 1 ⊗ₜ[k] x) =
      (F.map (λ_ X).inv).hom x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (Functor.LaxMonoidal.left_unitality_inv F X)

private theorem right_unit_vector {X : C} (x : F.obj X) :
    (Functor.Monoidal.μIso F X (𝟙_ C)).hom.hom (x ⊗ₜ[k] unitEquiv k F 1) =
      (F.map (ρ_ X).inv).hom x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (Functor.LaxMonoidal.right_unitality_inv F X)

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- Evaluation of the coproduct at the unit vector in the first factor. -/
theorem comul_unit_left (a : End F) {X : C} (x : F.obj X) :
    TensorProduct.map (endEvaluation F _ (unitEquiv k F 1)) (endEvaluation F X x)
      (comul k F a) = unitEquiv k F 1 ⊗ₜ[k] endEvaluation F X x a :=
  comulOfTensorIso_unit_left k F (unitEquiv k F) (Functor.Monoidal.μNatIso F)
    (fun x => left_unit_vector k F x) a x

/-- Evaluation of the coproduct at the unit vector in the second factor. -/
theorem comul_unit_right (a : End F) {X : C} (x : F.obj X) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F _ (unitEquiv k F 1))
      (comul k F a) = endEvaluation F X x a ⊗ₜ[k] unitEquiv k F 1 :=
  comulOfTensorIso_unit_right k F (unitEquiv k F) (Functor.Monoidal.μNatIso F)
    (fun x => right_unit_vector k F x) a x

/-- The left unit constraint gives `(ε ⊗ id) Δ(a) = 1 ⊗ a`. -/
theorem rTensor_counit_comul :
    (Algebra.TensorProduct.map (counit k F) (.id k (End F))).comp (comul k F) =
      (Algebra.TensorProduct.lid k (End F)).symm := by
  refine AlgHom.ext fun a => (TensorProduct.lid k (End F)).injective ?_
  exact (counit_left_of_unit k F (unitEquiv k F) a (comul k F a)
    (fun _ x => comul_unit_left k F a x)).trans
      ((TensorProduct.lid k (End F)).apply_symm_apply a).symm

/-- The right unit constraint gives `(id ⊗ ε) Δ(a) = a ⊗ 1`. -/
theorem lTensor_counit_comul :
    (Algebra.TensorProduct.map (.id k (End F)) (counit k F)).comp (comul k F) =
      (Algebra.TensorProduct.rid k k (End F)).symm := by
  refine AlgHom.ext fun a => (TensorProduct.rid k (End F)).injective ?_
  exact (counit_right_of_unit k F (unitEquiv k F) a (comul k F a)
    (fun _ x => comul_unit_right k F a x)).trans
      ((TensorProduct.rid k (End F)).apply_symm_apply a).symm

end CatLib.FiberEnd
