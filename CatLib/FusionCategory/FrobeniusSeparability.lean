/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:35:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.FrobeniusComultiplication
public import CatLib.TensorCategory.Module.FrobeniusPairing
public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.FusionCategory.Center.RegularTrace

/-! # Separability from a nonzero Drinfeld trace

For a commutative algebra with simple regular module, the Casimir element
of a Frobenius form `t` satisfies `t(μ(Casimir)) = tr(d_A)`. A nonzero
trace thus makes `μ ∘ Δ` an automorphism of the regular bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] (t : A ⟶ 𝟙_ C) [IsIso (toDual t)]

/-- The perfect pairing `t(ab)` exhibits `A` as its own dual, with
coevaluation obtained from `𝟙 → A ⊗ Aᘁ` by applying the inverse transpose. -/
@[instance_reducible] def exactPairing : ExactPairing A A := exactPairingCongrRight (asIso (toDual t))

/-- The pairing of the two Casimir factors gives the Drinfeld trace of `A`. -/
theorem casimir_trace : (exactPairing t).coevaluation' ≫ μ[A] ≫ t =
    (leftQuantumTrace (drinfeldIso A).hom).asHom := by
  change (η_ A (Aᘁ) ≫ A ◁ inv (toDual t)) ≫ μ[A] ≫ t =
    η_ A (Aᘁ) ≫ (drinfeldIso A).hom ▷ (Aᘁ : C) ≫ ε_ _ _
  rw [Category.assoc, FusionCenter.drinfeldIso_evaluation]
  congr 1
  rw [← IsCommMonObj.mul_comm (X := A), Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← toDual_evaluation, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]

section
variable {V : Type*} [Category* V] (k : Type*) [Field k] [FusionCategory k V]
  [BraidedCategory V] (B : Mon V) [IsCommMonObj B.X] [Simple (RightModules.regular B.X)]

/-- A commutative algebra with simple regular module in a braided fusion
category is separable whenever `tr(d_B) ≠ 0`. No pivotal structure is required. -/
theorem separable_of_drinfeldTrace
    (hn : (leftQuantumTrace (drinfeldIso B.X).hom).asHom ≠ 0) : IsSeparableAlgebraObject B.X := by
  obtain ⟨t, ht⟩ := FusionCenter.regular_trace_unit (drinfeldIso B.X).hom η[B.X] μ[B.X] (MonObj.one_mul _)
  have nt : t ≠ 0 := fun z => hn (by rw [← ht, z, comp_zero])
  let : IsIso (toDual t) := isIso_of_simple_regular k nt
  let : ExactPairing B.X B.X := exactPairing t
  let s := comul B.X
  have cap : ε_ B.X B.X = μ[B.X] ≫ t := toDual_evaluation t
  let d := Bimodule.comultiplicationHom B s (comul_bimodule t cap)
  let p := d ≫ Bimodule.multiplicationCover B
  have nz : s ≫ μ[B.X] ≠ 0 := by
    intro z
    apply hn
    rw [← casimir_trace t]
    change η_ B.X B.X ≫ μ[B.X] ≫ t = 0
    rw [← unit_comul, Category.assoc, ← Category.assoc s, z, zero_comp, comp_zero]
  have nr : p.f ≠ 0 := fun z => nz (congrArg Monad.Algebra.Hom.f z)
  let : Simple ((Bimodule.toActionModules B B).obj (Bimod.regular B)).A :=
    inferInstanceAs (Simple (RightModules.regular B.X))
  let : IsIso p.f := isIso_of_hom_simple nr
  let : IsIso p := Monad.algebra_iso_of_iso _ p
  apply (Bimodule.separable_iff_split_multiplicationCover B).2
  exact IsSplitEpi.mk' ⟨inv p ≫ d, by rw [Category.assoc]; exact IsIso.inv_hom_id p⟩
end
end CatLib.FrobeniusPairing
