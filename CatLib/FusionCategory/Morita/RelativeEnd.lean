/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:06:44 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BalancedEnd
public import CatLib.TensorCategory.Module.CanonicalDimension
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.FusionCategory.IndecomposablePresentation

/-! # Internal ends as relative tensor products with the dual -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing.MatrixEnd
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M : RightModules A} {H : C} (a : ModuleInternalHom C M M H)
local notation "J" => M.A
local notation "D" => (M.Aᘁ : C)
local notation "W" => M.A ⊗ (M.Aᘁ : C)

/-- The splitting idempotent (2.4) of Kong–Runkel. The lift inserts
the separability element and acts by its first leg on the right module. -/
theorem projector :
    letI := left k p (J)
    proj h a ≫ inc a = lift h M ▷ (D) ≫ (α_ (J) A (D)).hom ≫ (J) ◁ dualActionMap M := by
  let := left k p (J)
  let := reversePairing p (J)
  have w := adjoint_projection k h a (𝟙 (W))
  dsimp only at w
  rw [Category.comp_id] at w
  rw [w,averageHom_apply,tensorRightHomEquiv_symm_naturality]
  erw [uncurry_action M M,Equiv.symm_apply_apply,Category.comp_id]
  rfl

theorem balanced :
    letI := left k p (J)
    letI := dualAction M
    relativeTensor.Balanced M.action (proj h a) := by
  let := left k p (J)
  let := dualAction M
  apply (balanced_iff k h a _).mpr
  rw [split,Category.comp_id]

/-- The coequalizer is isomorphic to any chosen representative of the
internal end. The forward map descends the averaging projection. -/
def comparison :
    letI := left k p (J)
    tensorDual M M ≅ H := by
  let := left k p (J)
  let := dualAction M
  let u := relativeTensor.homEquiv M.action (N := D) H
  let f := u.symm ⟨proj h a,balanced k h a⟩
  have w : tensorDualπ M M ≫ f = proj h a :=
    congrArg Subtype.val (u.apply_symm_apply ⟨_,balanced k h a⟩)
  refine ⟨f,inc a ≫ tensorDualπ M M,?_,by rw [Category.assoc,w,split]⟩
  apply (cancel_epi (tensorDualπ M M)).mp
  rw [← Category.assoc,w,Category.comp_id]
  exact (balanced_iff k h a _).mp (relativeTensor.balanced_π M.action)

theorem comparison_π :
    letI := left k p (J)
    tensorDualπ M M ≫ (comparison k h a).hom = proj h a := by
  let := left k p (J)
  let := dualAction M
  exact congrArg Subtype.val ((relativeTensor.homEquiv M.action (N := D) H).apply_symm_apply
    ⟨proj h a,balanced k h a⟩)

include h a in
open scoped MonoidalLeftAction in
theorem haploid_iff :
    Module.finrank k (𝟙_ C ⟶ H) = 1 ↔ Simple M := by
  let := RightModules.linearModuleCategory k A
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A
  let : (MonoidalLeftAction.actionRight C M).Additive := Functor.additive_of_preserves_binary_products _
  have w := ((ModuleInternalHom.actingHomLinearEquiv k a (𝟙_ C)) ≪≫ₗ
    Linear.homCongr k (λₗ[C] M) (Iso.refl M)).finrank_eq
  rw [w]
  exact ⟨(RightModules.semisimple_of_fusion k (separable h) M).simple_of_end_finrank_one k,
    fun s => finrank_endomorphism_simple_eq_one k M⟩

end CatLib.FrobeniusPairing.MatrixEnd
