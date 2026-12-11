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
    (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- The unit map of the monoidal functor, as a linear equivalence. -/
def unitEquiv : k ≃ₗ[k] F.obj (𝟙_ C) :=
  (Functor.Monoidal.εIso F).toLinearEquiv

private theorem unit_smul (r : k) :
    unitEquiv k F r = r • unitEquiv k F 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

private theorem unit_action (a : End F) (v : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom v =
      (unitEquiv k F).symm ((a.asHom.app (𝟙_ C)).hom (unitEquiv k F 1)) • v := by
  let c := (unitEquiv k F).symm ((a.asHom.app (𝟙_ C)).hom (unitEquiv k F 1))
  change _ = c • v
  obtain ⟨r, rfl⟩ := (unitEquiv k F).surjective v
  have hu : (a.asHom.app (𝟙_ C)).hom (unitEquiv k F 1) = c • unitEquiv k F 1 :=
    ((unitEquiv k F).apply_symm_apply _).symm.trans (unit_smul k F c)
  rw [unit_smul k F r, map_smul, hu, smul_comm]

/-- EGNO's scalar `a₁`, obtained by transporting the component at the unit
along the unit isomorphism of `F`. -/
def counit : End F →ₐ[k] k where
  toFun a := (unitEquiv k F).symm ((a.asHom.app (𝟙_ C)).hom (unitEquiv k F 1))
  map_one' := (unitEquiv k F).symm_apply_apply 1
  map_zero' := map_zero (unitEquiv k F).symm
  map_add' _ _ := map_add (unitEquiv k F).symm _ _
  map_mul' a b := by
    change (unitEquiv k F).symm ((a.asHom.app (𝟙_ C)).hom
      ((b.asHom.app (𝟙_ C)).hom (unitEquiv k F 1))) = _
    rw [unit_action k F a, map_smul, smul_eq_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one (R := k) (A := End F)]
    change (unitEquiv k F).symm (r • unitEquiv k F 1) = r
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one]

theorem counit_apply (a : End F) :
    counit k F a = (unitEquiv k F).symm ((a.asHom.app (𝟙_ C)).hom (unitEquiv k F 1)) := rfl

/-- The counit is the scalar by which the component at the unit acts. -/
theorem app_unit (a : End F) (v : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom v = counit k F a • v :=
  unit_action k F a v

private theorem left_unit_vector {X : C} (x : F.obj X) :
    (Functor.Monoidal.μIso F (𝟙_ C) X).hom.hom (unitEquiv k F 1 ⊗ₜ[k] x) =
      (F.map (λ_ X).inv).hom x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (Functor.LaxMonoidal.left_unitality_inv F X)

private theorem right_unit_vector {X : C} (x : F.obj X) :
    (Functor.Monoidal.μIso F X (𝟙_ C)).hom.hom (x ⊗ₜ[k] unitEquiv k F 1) =
      (F.map (ρ_ X).inv).hom x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (Functor.LaxMonoidal.right_unitality_inv F X)

private theorem eval_rTensor {X : C} (x : F.obj X) (z : End F ⊗[k] End F) :
    endEvaluation F X x ((TensorProduct.lid k (End F))
      (Algebra.TensorProduct.map (counit k F) (AlgHom.id k (End F)) z)) =
    TensorProduct.lid k (F.obj X) (TensorProduct.map (unitEquiv k F).symm.toLinearMap
      LinearMap.id (TensorProduct.map (endEvaluation F _ (unitEquiv k F 1))
        (endEvaluation F X x) z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.lid_tmul,
      map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem eval_lTensor {X : C} (x : F.obj X) (z : End F ⊗[k] End F) :
    endEvaluation F X x ((TensorProduct.rid k (End F))
      (Algebra.TensorProduct.map (AlgHom.id k (End F)) (counit k F) z)) =
    TensorProduct.rid k (F.obj X) (TensorProduct.map LinearMap.id
      (unitEquiv k F).symm.toLinearMap (TensorProduct.map (endEvaluation F X x)
        (endEvaluation F _ (unitEquiv k F 1)) z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.rid_tmul,
      map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- Evaluation of the coproduct at the unit vector in the first factor. -/
theorem comul_unit_left (a : End F) {X : C} (x : F.obj X) :
    TensorProduct.map (endEvaluation F _ (unitEquiv k F 1)) (endEvaluation F X x)
      (comul k F a) = unitEquiv k F 1 ⊗ₜ[k] endEvaluation F X x a := by
  have h := congrArg (fun f => ModuleCat.Hom.hom f x) (a.asHom.naturality (λ_ X).inv)
  change (a.asHom.app (𝟙_ C ⊗ X)).hom ((F.map (λ_ X).inv).hom x) =
    (F.map (λ_ X).inv).hom ((a.asHom.app X).hom x) at h
  rw [comul_apply, left_unit_vector, h, ← left_unit_vector]
  exact (Functor.Monoidal.μIso F _ _).toLinearEquiv.symm_apply_apply _

/-- Evaluation of the coproduct at the unit vector in the second factor. -/
theorem comul_unit_right (a : End F) {X : C} (x : F.obj X) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F _ (unitEquiv k F 1))
      (comul k F a) = endEvaluation F X x a ⊗ₜ[k] unitEquiv k F 1 := by
  have h := congrArg (fun f => ModuleCat.Hom.hom f x) (a.asHom.naturality (ρ_ X).inv)
  change (a.asHom.app (X ⊗ 𝟙_ C)).hom ((F.map (ρ_ X).inv).hom x) =
    (F.map (ρ_ X).inv).hom ((a.asHom.app X).hom x) at h
  rw [comul_apply, right_unit_vector, h, ← right_unit_vector]
  exact (Functor.Monoidal.μIso F _ _).toLinearEquiv.symm_apply_apply _

/-- The left unit constraint gives `(ε ⊗ id) Δ(a) = 1 ⊗ a`. -/
theorem rTensor_counit_comul :
    (Algebra.TensorProduct.map (counit k F) (.id k (End F))).comp (comul k F) =
      (Algebra.TensorProduct.lid k (End F)).symm := by
  refine AlgHom.ext fun a => (TensorProduct.lid k (End F)).injective ?_
  refine ext k F fun X x => ?_
  rw [AlgHom.comp_apply, eval_rTensor, comul_unit_left]
  change _ = endEvaluation F X x ((TensorProduct.lid k (End F)) (1 ⊗ₜ[k] a))
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, one_smul, one_smul, LinearMap.id_apply]

/-- The right unit constraint gives `(id ⊗ ε) Δ(a) = a ⊗ 1`. -/
theorem lTensor_counit_comul :
    (Algebra.TensorProduct.map (.id k (End F)) (counit k F)).comp (comul k F) =
      (Algebra.TensorProduct.rid k k (End F)).symm := by
  refine AlgHom.ext fun a => (TensorProduct.rid k (End F)).injective ?_
  refine ext k F fun X x => ?_
  rw [AlgHom.comp_apply, eval_lTensor, comul_unit_right]
  change _ = endEvaluation F X x ((TensorProduct.rid k (End F)) (a ⊗ₜ[k] 1))
  rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, one_smul, one_smul, LinearMap.id_apply]

end CatLib.FiberEnd
