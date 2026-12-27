/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:20:02 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.AdjointPartialTrace
public import CatLib.FusionCategory.Dimension.IntrinsicCondensation
public import CatLib.Modular.ReverseRibbonData
public import CatLib.TensorCategory.GlobalDim.Choice

/-! # Ribbon dimension of a connected étale algebra

The free-module functor is dominant and its central lift is fully faithful. With the
positive tensor product of right modules we use the reverse ribbon structure on the
source. Its pivotal dimensions agree with the original ones.

The index formula is the dimension step of Kirillov–Ostrik, Theorem 4.5.
The free-module argument follows the idea in quantum-topology (4934c65),
`TensorCat.ProjMod.globalDim_mul_ribbonScalarDim`. Here the calculation
uses the action of a dominant central functor and the adjoint module structure.
-/

public section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter CentralCondensation TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)
  (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)

include nd ht

/-- The dimension of an untwisted connected étale algebra is the intrinsic index
of its category of right modules. -/
theorem RightModules.intrinsicDim_mul_ribbonDim :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    globalDim k (RightModules A) * pivotalDimension k r.toPivotal A = globalDim k C := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let J := induction A
  let U := Monad.forget (rightModuleMonad A)
  have a : J ⋙ Center.forget (RightModules A) ⊣ U :=
    (RightModules.freeAdjunction A).ofNatIsoLeft (inductionForgetIso A).symm
  have dom (Y : RightModules A) : ∃ X, Nonempty (Retract Y (J.obj X).1) := by
    let i := (RightModules.nonempty_freeRetract h.1.2 Y).some
    exact ⟨Y.A, ⟨i.trans (Retract.ofIso ((inductionForgetIso A).symm.app Y.A))⟩⟩
  let ff := inductionFullyFaithful k A nd h.2
  let := ff.full
  let := ff.faithful
  let : J.Linear k := inductionLinear k A
  let : J.Additive := inductionAdditive k A
  let : U.Linear k := by infer_instance
  let br := inductionBraided A
  let s := r.reverse
  have eq : (letI := reverseBraiding C; pivotalDimension k s.toPivotal A) =
      pivotalDimension k r.toPivotal A := by
    let := SimpleClass.fintype k C
    rw [pivotalDimension_sum_simples k, pivotalDimension_sum_simples k r.toPivotal]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (reverseRibbon_dimension_over k r i)
  rw [← eq]
  have hs : r.θ.inv.app A = 𝟙 A := by
    have e := r.θ.hom_inv_id_app A
    erw [ht, Category.id_comp] at e
    exact e
  let := reverseBraiding C
  let : J.Braided := br
  exact TensorFunctor.central_index k J U a dom s hs

/-- The intrinsic dimension of the local modules times the square of the
ribbon dimension of the algebra is the ambient global dimension. -/
theorem LocalModules.intrinsicDim_mul_sq_ribbonDim :
    letI := h.1.1
    letI := (LocalModules.braidedFusion k A h).rigid
    globalDim k (LocalModules A) * pivotalDimension k r.toPivotal A ^ 2 = globalDim k C := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := (LocalModules.braidedFusion k A h).rigid
  rw [LocalModules.intrinsicDim k A h nd, div_mul_eq_mul_div, ← mul_pow,
    RightModules.intrinsicDim_mul_ribbonDim k A h nd r ht, sq,
    mul_div_cancel_right₀ _ (FusionCategory.intrinsicDim_ne_zero k C)]

omit ht in
/-- The dimension index is unchanged if the right duals of the
right modules are chosen independently of the separability splitting. -/
theorem RightModules.ribbonScalarDim_eq_index :
    letI := h.1.1
    ∀ [RightRigidCategory (RightModules A)] (θ : 𝟭 C ≅ 𝟭 C),
      IsPremodular k θ → θ.hom.app A = 𝟙 A →
        ribbonScalarDim k θ A = globalDim k C / globalDim k (RightModules A) := by
  let := h.1.1
  intro R θ hθ hA
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := AdmitsFusion.ofExisting k (RightModules A)
  let s := RibbonStructure.ofTwist θ hθ.2
  change ribbonScalarDim k s.θ A = _
  rw [globalDim_eq_of_rightRigid k (RightModules A) R
      (RightModules.rigid k A h.1.2).toRightRigidCategory,
    eq_div_iff (FusionCategory.intrinsicDim_ne_zero k (RightModules A)), mul_comm,
    ribbonScalarDim_eq_trace, ribbonTrace_id_eq_pivotalDimension]
  exact RightModules.intrinsicDim_mul_ribbonDim k A h nd s hA

end CatLib
