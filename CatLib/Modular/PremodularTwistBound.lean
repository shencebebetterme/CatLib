/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:01:27 +08:00
-/
module

public import CatLib.Modular.VafaCharacterBound
public import CatLib.Modular.VafaCentralChargeBound
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # The premodular twist bound, EGNO Corollary 8.18.2(i)

Apply the weighted Vafa calculation to all characters. For each character,
the formal codegree divides the global dimension by the projector on the
induced unit. No nondegeneracy assumption on the braiding is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CatLib.Vafa
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "D" => ∑ i : I, ribbonSimpleDimensionOver k r i ^ 2
local notation "θ" => twistUnit k r

omit [CharZero k] [BraidedCategory C] in
/-- The numbered table's Casimir maps to the formal codegree on the
categorical Grothendieck ring. -/
theorem character_casimir_eq_dualCodegree {n : ℕ} (e : Fin n ≃ SimpleClass C)
    (χ : (categoryTable_laws k e).regularAlgebra →+* k) :
    χ (categoryTable_laws k e).casimirElement =
      CharacterProjector.dualCodegree (χ.comp (categoryTableRingEquiv k e).symm.toRingHom) := by
  let h := categoryTable_laws k e
  let f := categoryTableRingEquiv k e
  let ψ := χ.comp f.symm.toRingHom
  have val (i) : ψ (GrothendieckRing.of (e i).rep) = χ (h.basis i) := by
    rw [← categoryTableRingEquiv_basis k e i]
    exact congrArg χ (f.symm_apply_apply _)
  rw [FusionTable.Laws.casimirElement, map_sum, CharacterProjector.dualCodegree, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  have := simple_rightDual k (e i).rep
  have iso : (fusionDualClass k (e i)).rep ≅ ((e i).repᘁ : C) := SimpleClass.repOfIso _
  have w := val (e.symm (fusionDualClass k (e i)))
  rw [Equiv.apply_symm_apply, GrothendieckRing.of_iso iso] at w
  rw [map_mul, mul_comm, ← w, ← val]

/-- The least common period of the simple twists divides the fifth power
of either square root of the global dimension. -/
theorem premodular_twistPeriod_divides_five_halves {z : k} (hz : z^2 = D) :
    IsIntegral ℤ (z^5 / (Finset.univ.lcm fun i : I => orderOf (θ i) : ℕ)) := by
  let e := (Fintype.equivFin I).symm
  have sym (i j p) : categoryTable k e i j p = categoryTable k e j i p :=
    (Linear.homCongr k (Iso.refl (e p).rep) (β_ (e i).rep (e j).rep)).finrank_eq
  have full : Finset.univ.image e = Finset.univ := by
    ext i
    simp
  have period := period_of_codegrees (categoryTable_laws k e) sym (fun i => θ (e i))
    (category_equations k r e)
    (by intro i; rw [Equiv.apply_symm_apply, twistUnit_dual])
    (fun i => twistUnit_isOfFinOrder k r _) z
  rw [← full, Finset.lcm_image]
  apply period
  intro χ hn
  rw [character_casimir_eq_dualCodegree k e χ] at hn ⊢
  obtain ⟨X, hx⟩ := CharacterProjector.dual_quotient_is_dimension _ r.isSpherical _ hn
  rw [hz, hx]
  exact pivotalDimension_isIntegral k _ X

/-- EGNO 8.18.2(i), including the period equation for the twist matrix. -/
theorem exists_premodular_twistMatrix_period {z : k} (hz : z^2 = D) :
    ∃ N : ℕ, 0 < N ∧ (Matrix.diagonal (twistScalar k r)) ^ N = 1 ∧ IsIntegral ℤ (z^5 / N) :=
  exists_twistMatrix_period_of_integral k r (premodular_twistPeriod_divides_five_halves k r hz)

end CatLib.FusionCenter
