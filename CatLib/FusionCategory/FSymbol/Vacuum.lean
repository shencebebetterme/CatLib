/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:06:08 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Dual

/-! # Vacuum coefficients and exact pairings

The unital vacuum coefficient of a self-dual label is the inverse of
the loop of any exact self-pairing. No pivotal structure is needed.
-/

@[expose] public section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {S : Type*} [Fintype S] {N : S → S → S → Prop}
    (R : Realization k C N) {o : S} {e : 𝟙_ C ≅ R.X o}
    (h : R.IsUnital o e) (i : S)
include h in
private theorem vacuum_coefficients (j : S) [ExactPairing (R.X i) (R.X j)] :
    ∃ b c : k, η_ (R.X i) (R.X j) = b • (e.hom ≫ R.v i j o) ∧
      ε_ (R.X i) (R.X j) = c • (R.w j i o ≫ e.inv) ∧
      b * c * R.fSymbol i j i i o o = 1 := by
  let X := R.X i
  let Y := R.X j
  obtain ⟨b,cup⟩ : ∃ b : k, η_ X Y = b • (e.hom ≫ R.v i j o) := by
    have m := R.eq_coeff_smul_v (e.inv ≫ η_ (R.X i) (R.X j))
    refine ⟨R.coeff o ((e.inv ≫ η_ X Y) ≫ R.w i j o),?_⟩
    simpa only [Iso.hom_inv_id_assoc,Linear.comp_smul] using congrArg (e.hom ≫ ·) m
  obtain ⟨c,cap⟩ : ∃ c : k, ε_ X Y = c • (R.w j i o ≫ e.inv) := by
    have m := R.eq_coeff_smul_w (ε_ (R.X i) (R.X j) ≫ e.hom)
    refine ⟨R.coeff o (R.v j i o ≫ ε_ X Y ≫ e.hom),?_⟩
    simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Linear.smul_comp] using
      congrArg (· ≫ e.inv) m
  have s := ExactPairing.evaluation_coevaluation X Y
  rw [cup,cap,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,← mul_smul,
    R.whiskerRight_v_comp_whiskerLeft_w h,← mul_smul] at s
  refine ⟨b,c,cup,cap,?_⟩
  have p := congrArg (fun f => R.coeff i ((λ_ X).inv ≫ f ≫ (ρ_ X).hom)) s
  simpa only [X,Linear.smul_comp,Linear.comp_smul,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    R.coeff_smul_id,R.coeff_id] using p

include h in
/-- Any exact pairing forces a nonzero zigzag entry, including for a pair
of non-isomorphic dual simples. -/
theorem vacuum_ne_zero (j : S) [ExactPairing (R.X i) (R.X j)] :
    R.fSymbol i j i i o o ≠ 0 := by
  obtain ⟨_,_,_,_,w⟩ := R.vacuum_coefficients h i j
  exact right_ne_zero_of_mul (w.symm ▸ one_ne_zero)

variable [ExactPairing (R.X i) (R.X i)]

include h in
/-- The closed loop times the vacuum F-symbol equals one. -/
theorem loop_mul_vacuum (a : N i i o) {δ : k}
    (loop : η_ (R.X i) (R.X i) ≫ ε_ (R.X i) (R.X i) = δ • 𝟙 (𝟙_ C)) :
    δ * R.fSymbol i i i i o o = 1 := by
  let X := R.X i
  obtain ⟨b,c,cup,cap,v⟩ := R.vacuum_coefficients h i i
  have w : b*c = δ := by
    change η_ X X ≫ ε_ X X = _ at loop
    rw [cup,cap,Linear.smul_comp,Linear.comp_smul,← mul_smul,Category.assoc,
      ← Category.assoc (R.v _ _ _),R.v_w _ _ _ a,Category.id_comp,Iso.hom_inv_id] at loop
    have t := congrArg (fun f => R.coeff o (e.inv ≫ f ≫ e.hom)) loop
    simpa only [Linear.smul_comp, Linear.comp_smul,Category.id_comp,Iso.inv_hom_id,
      R.coeff_smul_id] using t
  rw [← w]
  exact v

end FSymbol.Realization
