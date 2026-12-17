/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:48:39 +08:00
-/
module

public import CatLib.LieTheory.LieGroups

/-! # Bi-invariant fields and fixed vectors of the adjoint action -/

@[expose] public section

namespace CatLib.LieTheory

open scoped Manifold

variable {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- A field fixed by both translations. Values at a general point are the left
and right translations of the value at the identity. -/
noncomputable def biInvariantFields (I : ModelWithCorners 𝕜 E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] :
    Submodule 𝕜 ((g : G) → TangentSpace I g) where
  carrier := {V | ∀ g, V g = mulInvariantVectorField (V 1) g ∧ V g = rightInvariantField (V 1) g}
  zero_mem' := by
    intro g
    exact ⟨(map_zero _).symm, (map_zero _).symm⟩
  add_mem' := by
    intro V W hV hW g
    obtain ⟨hl, hr⟩ := hV g
    obtain ⟨hl', hr'⟩ := hW g
    constructor <;> simp only [Pi.add_apply, mulInvariantVectorField, rightInvariantField, map_add] <;>
      first | exact congrArg₂ (· + ·) hl hl' | exact congrArg₂ (· + ·) hr hr'
  smul_mem' := by
    intro c V hV g
    obtain ⟨hl, hr⟩ := hV g
    constructor <;> simp only [Pi.smul_apply, mulInvariantVectorField, rightInvariantField, map_smul] <;>
      first | exact congrArg (c • ·) hl | exact congrArg (c • ·) hr

/-- Tangents at the identity fixed by the differential of each conjugation. -/
noncomputable def adjointFixedVectors (I : ModelWithCorners 𝕜 E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] : Submodule 𝕜 (GroupLieAlgebra I G) :=
  ⨅ g : G, LinearMap.ker ((mfderiv I I (fun x : G ↦ g * x * g⁻¹) 1).toLinearMap - LinearMap.id)

omit [LieGroup I 1 G] in
private theorem mem_adjointFixedVectors {v : GroupLieAlgebra I G} :
    v ∈ adjointFixedVectors I G ↔ ∀ g : G, mfderiv I I (fun x : G ↦ g * x * g⁻¹) 1 v = v := by
  simp only [adjointFixedVectors, Submodule.mem_iInf, LinearMap.mem_ker]
  apply forall_congr'
  intro g
  let f : E →L[𝕜] E := mfderiv I I (fun x : G ↦ g * x * g⁻¹) 1
  let x : E := v
  change f x - x = 0 ↔ f x = x
  exact sub_eq_zero

set_option backward.isDefEq.respectTransparency false in
/-- Equality of left and right translates is equivalent to invariance under conjugation. -/
theorem translations_eq_iff_adjoint_fixed (v : GroupLieAlgebra I G) :
    (∀ g : G, mulInvariantVectorField v g = rightInvariantField v g) ↔
      v ∈ adjointFixedVectors I G := by
  rw [mem_adjointFixedVectors]
  have hL (a : G) : MDiff (fun x : G ↦ a * x) := mdifferentiable_mul_left
  have hR (a : G) : MDiff (fun x : G ↦ x * a) := mdifferentiable_mul_right
  constructor
  · intro h g
    have hc : (fun x : G ↦ g * x * g⁻¹) = (· * g⁻¹) ∘ (g * ·) := rfl
    rw [hc, mfderiv_comp (I' := I) _ (hR _ _) (hL _ _)]
    change mfderiv I I (· * g⁻¹) (g * 1) (mulInvariantVectorField v g) = v
    rw [h, mul_one]
    exact (rightInvariantField_mul v g g⁻¹).trans
      ((congrArg (fun a : G ↦ (rightInvariantField v a : E)) (mul_inv_cancel g)).trans
        (rightInvariantField_one v))
  · intro h g
    have hc : (fun x : G ↦ g * x) = (· * g) ∘ (fun x : G ↦ g * x * g⁻¹) := by
      funext x
      simp
    change mfderiv I I (g * ·) 1 v = mfderiv I I (· * g) 1 v
    have hC : MDiff (fun x : G ↦ g * x * g⁻¹) := (hR g⁻¹).comp (hL g)
    rw [hc]
    erw [mfderiv_comp (I' := I) _ (hR g _) (hC _)]
    change mfderiv I I (· * g) (g * 1 * g⁻¹) (mfderiv I I (fun x : G ↦ g * x * g⁻¹) 1 v) = _
    rw [h]
    exact congrArg (fun a : G ↦ (mfderiv I I (· * g) a v : E)) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at one identifies bi-invariant fields with the tangents fixed by
all adjoint operators. Its inverse extends a tangent by left translation. -/
noncomputable def biInvariantFieldEquivAdjointFixed :
    biInvariantFields I G ≃ₗ[𝕜] adjointFixedVectors I G where
  toFun V := ⟨V.val 1, (translations_eq_iff_adjoint_fixed _).mp
    (fun g ↦ (V.property g).1.symm.trans (V.property g).2)⟩
  invFun v := ⟨mulInvariantVectorField v.val, by
    have h := (translations_eq_iff_adjoint_fixed _).mpr v.property
    have he : mulInvariantVectorField v.val 1 = v.val := by
      rw [h, rightInvariantField_one]
    intro g
    rw [he]
    exact ⟨rfl, h g⟩⟩
  left_inv V := Subtype.ext (funext fun g ↦ (V.property g).1.symm)
  right_inv v := Subtype.ext (by
    change mulInvariantVectorField v.val 1 = v.val
    rw [(translations_eq_iff_adjoint_fixed _).mpr v.property, rightInvariantField_one])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CatLib.LieTheory
