/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:32:22 +08:00
-/
module

public import CatLib.Modular.BalancedVafaEquations
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Vafa's theorem for a balancing on a braided fusion category

Balancing gives the determinant relations independently of compatibility
with duality. Apply the two parts of the Vafa equations to the scalars of
the balancing and their duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.Vafa

open CategoryTheory MonoidalCategory CatLib.FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]

/-- Each simple scalar of a balancing has finite order, i.e. `θᵢ ^ n = 1`
for some positive `n`. -/
theorem balancedTwist_isOfFinOrder (t : BraidingTwist C) (i : SimpleClass C) :
    IsOfFinOrder (balancedTwistScalar k t i) := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  have comm (a b c) : categoryTable k e a b c = categoryTable k e b a c :=
    (Linear.homCongr k (Iso.refl (e c).rep) (β_ (e a).rep (e b).rep)).finrank_eq
  have h := (Balanced.category_equations k t e).isOfFinOrder (categoryTable_laws k e)
    comm (e.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact (Units.coeHom k).isOfFinOrder h

variable [Linear ℂ C] [IsFusionCategory ℂ C]

/-- Over `ℂ` every simple twist scalar satisfies `‖θᵢ‖ = 1`. -/
theorem balancedTwist_norm_one (t : BraidingTwist C) (i : SimpleClass C) :
    ‖balancedTwistScalar ℂ t i‖ = 1 := by
  obtain ⟨n, pos, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (balancedTwist_isOfFinOrder ℂ t i)
  exact Complex.norm_eq_one_of_pow_eq_one he pos.ne'

end CatLib.Vafa
