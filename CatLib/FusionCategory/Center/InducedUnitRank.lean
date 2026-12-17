/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:45:28 +08:00
-/
module

public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Center.Fusion

/-! # The endomorphism dimension of central induction of the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib
open FusionCenter CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- The dimension of the central endomorphisms of I(1) equals the rank. -/
theorem inducedUnit_end_finrank_over :
    let U := centralInductionObj (C := C) k (𝟙_ C)
    Module.finrank k (U ⟶ U) = Fintype.card (SimpleClass C) := by
  intro U
  let A := 𝟙_ C
  let : Simple A := FusionCategory.simpleUnit k
  let W (i : SimpleClass C) := (i.rep ⊗ A) ⊗ (i.repᘁ : C)
  let a := (inductionAdjunction (C := C) k).2
  let e : (A ⟶ ⨁ W) ≃ₗ[k] ((i : SimpleClass C) → A ⟶ W i) := {
    toFun := fun f i => f ≫ biproduct.π W i
    invFun := biproduct.lift
    left_inv := fun f => by ext; simp
    right_inv := fun f => by funext; simp
    map_add' := fun f g => by funext; simp
    map_smul' := fun r f => by funext; simp }
  have d (i : SimpleClass C) : Module.finrank k (A ⟶ W i) = 1 := by
    let l := (tensorRightHomLinearEquiv k A i.rep (i.repᘁ) (i.rep ⊗ A)).symm ≪≫ₗ
      Linear.homCongr k (λ_ i.rep) (ρ_ i.rep)
    exact l.finrank_eq.trans (by simp [simpleClass_hom_finrank])
  calc
    _ = Module.finrank k ((⨁ W) ⟶ A) := (adjointHomLinearEquiv k a U A).finrank_eq
    _ = Module.finrank k (A ⟶ ⨁ W) := (simple_hom_finrank_swap k A (⨁ W)).symm
    _ = _ := by rw [e.finrank_eq, Module.finrank_pi_fintype]; simp [d]

end CatLib
