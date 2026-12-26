/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The braiding and the twist on the finite-dimensional representations of a quasitriangular
and of a ribbon Hopf algebra.
-/
public import CatLib.HopfAlgebra.RepBraiding
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
/-! # The braiding and the twist of a ribbon Hopf algebra -/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The action of the two-tensors of `A` on the tensor product of the spaces of two
representations: `a ⊗ b` sends `m ⊗ n` to `a m ⊗ b n`. -/
noncomputable def tensorAction (M N : FDRep k A) :
    A ⊗[k] A →ₐ[k] Module.End k (M.V ⊗[k] N.V) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M.V) (N := N.V)).comp
    (Algebra.TensorProduct.map M.ρ N.ρ)

/-- The linear isomorphism under the braiding of two representations: the action of `R` on
`M ⊗ N` followed by the flip `m ⊗ n ↦ n ⊗ m`.  Its inverse is the flip followed by the action
of `R⁻¹`. -/
noncomputable def braidingEquiv (hR : IsUniversalRMatrix k R) (M N : FDRep k A) :
    M.V ⊗[k] N.V ≃ₗ[k] N.V ⊗[k] M.V :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ tensorAction M N R)
    (tensorAction M N (Ring.inverse R) ∘ₗ (TensorProduct.comm k M.V N.V).symm.toLinearMap)
    (braidMap_comp_extTensorRep_inverse hR.isUnit M.ρ N.ρ)
    (extTensorRep_inverse_comp_braidMap hR.isUnit M.ρ N.ρ)

/-- The braiding of two representations, an isomorphism of representations from `M ⊗ N` to
`N ⊗ M`: the action of `R` followed by the flip. -/
noncomputable def braiding (hR : IsUniversalRMatrix k R) (M N : FDRep k A) : M ⊗ N ≅ N ⊗ M :=
  isoOfLinearEquiv (braidingEquiv hR M N) (isRepHom_braidMap hR M.ρ N.ρ)

/-- The braided monoidal category of finite-dimensional representations of a quasitriangular
Hopf algebra `(A, R)`: the braiding `c_{M,N}` from `M ⊗ N` to `N ⊗ M` is the action of the
universal R-matrix `R` on `M ⊗ N` followed by the flip of the two factors, so that
`c_{M,N} (m ⊗ n) = ∑ β n ⊗ α m` for `R = ∑ α ⊗ β`.

See more: egno-tensor-categories p.215
See more: egno-tensor-categories p.216 -/
@[instance_reducible]
noncomputable def braidedCategory (hR : IsUniversalRMatrix k R) :
    BraidedCategory (FDRep k A) where
  braiding := braiding hR
  braiding_naturality_right M {N N'} f :=
    hom_ext (braidMap_natural R (IsRepHom.id M.ρ) f.2)
  braiding_naturality_left {M M'} f N :=
    hom_ext (braidMap_natural R f.2 (IsRepHom.id N.ρ))
  hexagon_forward M N P := by
    apply hom_ext
    rw [comp_val, comp_val, comp_val, comp_val, associator_hom_val, associator_hom_val,
      associator_hom_val, whiskerRight_val, whiskerLeft_val]
    change ((TensorProduct.assoc k N.V P.V M.V).toLinearMap ∘ₗ
        braidMap R M.ρ (tensorRep N.ρ P.ρ)) ∘ₗ (TensorProduct.assoc k M.V N.V P.V).toLinearMap =
      ((braidMap R M.ρ P.ρ).lTensor N.V ∘ₗ (TensorProduct.assoc k N.V M.V P.V).toLinearMap) ∘ₗ
        (braidMap R M.ρ N.ρ).rTensor P.V
    rw [braidMap_tensorRep_right hR M.ρ N.ρ P.ρ]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  hexagon_reverse M N P := by
    apply hom_ext
    rw [comp_val, comp_val, comp_val, comp_val, associator_inv_val, associator_inv_val,
      associator_inv_val, whiskerRight_val, whiskerLeft_val]
    change ((TensorProduct.assoc k P.V M.V N.V).symm.toLinearMap ∘ₗ
        braidMap R (tensorRep M.ρ N.ρ) P.ρ) ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap =
      ((braidMap R M.ρ P.ρ).rTensor N.V ∘ₗ
        (TensorProduct.assoc k M.V P.V N.V).symm.toLinearMap) ∘ₗ
          (braidMap R N.ρ P.ρ).lTensor M.V
    rw [braidMap_tensorRep_left hR M.ρ N.ρ P.ρ]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

end FDRep

end Hopf
