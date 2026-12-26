/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Traces and dimensions for the pivotal structure of a pivotal element on the finite-dimensional
representations of a Hopf algebra.
-/
public import CatLib.HopfAlgebra.FDRep.Pivotal
public import CatLib.TensorCategory.UnitScalar

@[expose] public section
open CatLib
/-! # Traces in `Hopf.FDRep` for the pivotal structure of a pivotal element -/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- The linear map under the pivotal isomorphism sends `m` to the evaluation at `g • m`. -/
theorem pivotalIso_hom_val (hg : IsPivotalElem k g) (M : FDRep k A) :
    (pivotalIso hg M).hom.1 = Module.Dual.eval k M.V ∘ₗ M.ρ g := rfl

/-- The inverse of the pivotal isomorphism sends the evaluation at `m` to `g⁻¹ • m`. -/
theorem pivotalIso_inv_val_comp_eval (hg : IsPivotalElem k g) (M : FDRep k A) :
    (pivotalIso hg M).inv.1 ∘ₗ Module.Dual.eval k M.V = M.ρ (antipode k g) := by
  refine LinearMap.ext fun m => ?_
  have h : Module.Dual.eval k M.V m = (pivotalIso hg M).hom.1 (M.ρ (antipode k g) m) := by
    rw [pivotalIso_hom_val, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
      hg.mul_antipode_cancel, map_one, Module.End.one_apply]
  rw [LinearMap.comp_apply, h, ← LinearMap.comp_apply, ← comp_val, Iso.hom_inv_id, id_val,
    LinearMap.id_apply]

/-- The identity of the unit object of the category of representations is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ (FDRep k A)) ≠ 0 := fun h =>
  one_ne_zero (α := k) (LinearMap.congr_fun (congrArg Subtype.val h) (1 : k))

/-- The right trace of an endomorphism `f`, for the pivotal structure of `g`, is the quantum
trace `Tr (g ∘ f)`. -/
theorem rightTrace_eq (hg : IsPivotalElem k g) {M : FDRep k A} (f : M ⟶ M) :
    @ChosenPivotal.leftTrace _ _ _ _ (pivotalCategory hg) M f =
      Hopf.quantumTraceB M.ρ g f.1 • 𝟙 (𝟙_ (FDRep k A)) :=
  quantumTrace_val (f ≫ (pivotalIso hg M).hom) (M.ρ g ∘ₗ f.1) rfl

/-- The left trace of an endomorphism `f`, for the pivotal structure of `g`, is the quantum
trace at the inverse of `g`, `Tr (S g ∘ f)`. -/
theorem leftTrace_eq (hg : IsPivotalElem k g) {M : FDRep k A} (f : M ⟶ M) :
    @ChosenPivotal.rightTrace _ _ _ _ (pivotalCategory hg) M f =
      Hopf.quantumTraceB M.ρ (antipode k g) f.1 • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [@ChosenPivotal.rightTrace_formula _ _ _ _ (pivotalCategory hg)]
  refine (coevaluation_whiskerLeft_evaluation_val ((pivotalIso hg M).inv ≫ f)).trans ?_
  rw [comp_val, LinearMap.comp_assoc, pivotalIso_inv_val_comp_eval, Hopf.quantumTraceB,
    LinearMap.trace_comp_comm']

end FDRep

end Hopf
