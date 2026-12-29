/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:41:33 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointSpectrum
public import CatLib.Classification.RankFive.Modular.AdjointHecke
public import CatLib.FusionCategory.IsotypicBasis

/-! # The crossing as a linear combination of two projectors

The dual channel in the square of simple 3 has multiplicity one, so every
choice of splitting gives the same isotypic projector. Evaluating on the
two output channels gives the unnormalized crossing in terms of this
canonical operator.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace AdjointThreeFour

section Fusion
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)
local notation "X" => SimpleClass.rep (e 3)
local notation "Y" => SimpleClass.rep (e 4)
include h

/-- The local projection is intrinsic to the marked fusion category. -/
theorem dual_projector (v : Retract Y (X ⊗ X)) :
    v.r ≫ v.i = (simpleSupportProjector ℂ (· = e 4)).app (X ⊗ X) := by
  have m : Module.finrank ℂ (Y ⟶ X ⊗ X) = 1 := by
    change categoryTable ℂ e 3 3 4 = _
    rw [h]
    decide
  simpa only [SimpleClass.of_rep] using Semisimple.isotypicProjector_of_retract ℂ v m

/-- The local projection is independent of both maps in the chosen splitting. -/
theorem dual_projector_eq (v w : Retract Y (X ⊗ X)) : v.r ≫ v.i = w.r ≫ w.i :=
  (dual_projector h v).trans (dual_projector h w).symm

end Fusion

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "X" => SimpleClass.rep (e 3)
local notation "q" => twistScalar ℂ r (e 3)
include h

/-- The crossing expressed without any choice of channel maps. -/
theorem crossing_eq_projector :
    (β_ X X).hom = (q ^ 2) • 𝟙 (X ⊗ X) +
      (-(q ^ 2 + q ^ 3)) • (show X ⊗ X ⟶ X ⊗ X from
        (simpleSupportProjector ℂ (· = e 4)).app (X ⊗ X)) := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) _)
  intro j f
  change f ≫ _ = f ≫ _
  by_cases n : f = 0
  · rw [n,Limits.zero_comp,Limits.zero_comp]
  rw [Preadditive.comp_add,Linear.comp_smul,Linear.comp_smul,Category.comp_id,
    comp_simpleSupportProjector]
  obtain ⟨i,rfl⟩ := e.surjective j
  have m : 0 < fusionMultiplicity ℂ X X (e i).rep :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,n⟩
  rw [multiplicity h] at m
  have nz := (primitive h r).ne_zero (by decide)
  rcases (by decide : ∀ i, 0 < rule 3 3 i → i = 2 ∨ i = 4) i m with rfl|rfl
  · rw [ite_eq_right (show e 2 ≠ e 4 from e.injective.ne (by decide)),smul_zero,add_zero]
    have a := (spectrum h r).1 f
    rw [Linear.comp_smul,pow_succ' q 2,mul_smul] at a
    exact smul_right_injective _ nz a
  · rw [ite_eq_left rfl,← add_smul,show q ^ 2 + -(q ^ 2 + q ^ 3) = -(q ^ 3) by ring]
    have a := (spectrum h r).2.1 f
    rw [Linear.comp_smul,pow_succ' q 3,← mul_neg,mul_smul] at a
    exact smul_right_injective _ nz a

/-- The two-eigenvalue formula for the actual braiding, in any splitting. -/
theorem crossing_eq (v : Retract (e 4).rep (X ⊗ X)) :
    (β_ X X).hom = (q ^ 2) • 𝟙 (X ⊗ X) + (-(q ^ 2 + q ^ 3)) • (v.r ≫ v.i) := by
  rw [dual_projector h v]
  exact crossing_eq_projector h r

/-- The unnormalized crossing satisfies the Hecke relation with roots
`q²` and `-q³`. -/
theorem quadratic :
    (β_ X X).hom ≫ (β_ X X).hom =
      (q ^ 5) • 𝟙 (X ⊗ X) + (q ^ 2 - q ^ 3) • (β_ X X).hom := by
  obtain ⟨v⟩ := (projector_retracts h).1
  rw [crossing_eq h r v]
  exact operator_square q v

end AdjointThreeFour
end CatLib
