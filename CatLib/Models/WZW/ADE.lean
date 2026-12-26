/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:09:48 +08:00
-/
module

public import CatLib.Models.WZW.Invariant
public import CatLib.Models.SlTwo.CategoricalADE

/-! # ADE invariants in Dynkin coordinates

In type A₁, passing from the general quantum group model to Dynkin labels
and then to highest weights gives the same ADE classification as for the
Racah model. This uses only the modular data of the two realizations.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A1
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ)

theorem invariant_iff (Z : Matrix (Label k) (Label k) ℂ) :
    (DynkinType.A 1 Nat.one_pos).IsInvariant k Z ↔ SlTwo.IsInvariant k
      (Z.submatrix (Weight.equivA1 k).symm (Weight.equivA1 k).symm) := by
  let e := (Weight.equivA1 k).symm
  have v : e 0 = Weight.vacuum _ k := (Weight.equivA1 k).injective
    ((Weight.equivA1 k).apply_symm_apply _)
  have s : ((DynkinType.A 1 Nat.one_pos).normalizedS k).submatrix e e =
      (SlTwo.sineMatrix k 0 0 : ℂ) • SlTwo.complexS k := by
    ext i j
    rw [Matrix.submatrix_apply,normalizedS_A1, Matrix.smul_apply, smul_eq_mul]
    unfold e
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change _ = _ * (↑(SlTwo.sMatrix k i j) : ℂ)
    rw [SlTwo.sMatrix_def,← Complex.ofReal_mul,mul_div_cancel₀ _ (SlTwo.sineMatrix_zero_zero_ne_zero k)]
  have d : (fun i => (e i).twist) = SlTwo.twist k := by
    funext i
    exact (twist_eq k _).trans (congrArg _ ((Weight.equivA1 k).apply_symm_apply _))
  rw [DynkinType.IsInvariant,← IsModularInvariant.reindex_iff e _ v,s,d]
  have n : (SlTwo.sineMatrix k 0 0 : ℂ) ≠ 0 := by exact_mod_cast SlTwo.sineMatrix_zero_zero_ne_zero k
  simpa only [one_mul] using IsModularInvariant.scale_iff (S := SlTwo.complexS k)
    (o := 0) (Z := Z.submatrix e e) (t := SlTwo.twist k) n (one_ne_zero : (1 : ℂ) ≠ 0)

theorem invariant_iff_ade (Z : Matrix (Label k) (Label k) ℂ) :
    (DynkinType.A 1 Nat.one_pos).IsInvariant k Z ↔ SlTwo.ADE k
      (Z.submatrix (Weight.equivA1 k).symm (Weight.equivA1 k).symm) :=
  (invariant_iff k Z).trans (SlTwo.invariant_iff_ade k _)

theorem invariant_ncard : {Z | (DynkinType.A 1 Nat.one_pos).IsInvariant k Z}.ncard = SlTwo.invariantCount k :=
  (IsModularInvariant.ncard_reindex (Weight.equivA1 k).symm _ _ (invariant_iff k)).trans
    (SlTwo.invariant_ncard k)

local notation "m" => quantumModel (DynkinType.A 1 Nat.one_pos) k
local notation "L" => SimpleClass (Model.C (m))

variable [fin : Fintype (SimpleClass (quantumModel (DynkinType.A 1 Nat.one_pos) k).C)]

theorem quantum_invariant_iff_ade (Z : Matrix L L ℂ) :
    @Model.IsInvariant _ k (m) fin Z ↔
      SlTwo.ADE k (Z.submatrix ((m).labels ∘ (Weight.equivA1 k).symm)
        ((m).labels ∘ (Weight.equivA1 k).symm)) :=
  (@quantumModel_invariant_iff (DynkinType.A 1 Nat.one_pos) k fin Z).trans (invariant_iff_ade k _)

theorem quantum_invariant_ncard :
    {Z | @Model.IsInvariant _ k (m) fin Z}.ncard = SlTwo.invariantCount k :=
  (@quantumModel_invariant_ncard (DynkinType.A 1 Nat.one_pos) k fin).trans (invariant_ncard k)

end CatLib.WZW.A1
