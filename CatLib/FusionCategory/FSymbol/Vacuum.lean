/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:06:08 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Dual

/-! # The vacuum coefficient from a self-pairing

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
    (h : R.IsUnital o e) (i : S) [ExactPairing (R.X i) (R.X i)]

include h in
/-- The closed loop times the vacuum F-symbol equals one. -/
theorem loop_mul_vacuum (a : N i i o) {δ : k}
    (loop : η_ (R.X i) (R.X i) ≫ ε_ (R.X i) (R.X i) = δ • 𝟙 (𝟙_ C)) :
    δ * R.fSymbol i i i i o o = 1 := by
  let X := R.X i
  obtain ⟨b,cup⟩ : ∃ b : k, η_ X X = b • (e.hom ≫ R.v i i o) := by
    have m := R.eq_coeff_smul_v (e.inv ≫ η_ (R.X i) (R.X i))
    refine ⟨R.coeff o ((e.inv ≫ η_ X X) ≫ R.w i i o),?_⟩
    simpa only [Iso.hom_inv_id_assoc,Linear.comp_smul] using congrArg (e.hom ≫ ·) m
  obtain ⟨c,cap⟩ : ∃ c : k, ε_ X X = c • (R.w i i o ≫ e.inv) := by
    have m := R.eq_coeff_smul_w (ε_ (R.X i) (R.X i) ≫ e.hom)
    refine ⟨R.coeff o (R.v i i o ≫ ε_ X X ≫ e.hom),?_⟩
    simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Linear.smul_comp] using
      congrArg (· ≫ e.inv) m
  have s := ExactPairing.evaluation_coevaluation X X
  rw [cup,cap,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,← mul_smul,
    R.whiskerRight_v_comp_whiskerLeft_w h,← mul_smul] at s
  have w : b*c = δ := by
    change η_ X X ≫ ε_ X X = _ at loop
    rw [cup,cap,Linear.smul_comp,Linear.comp_smul,← mul_smul,Category.assoc,
      ← Category.assoc (R.v _ _ _),R.v_w _ _ _ a,Category.id_comp,Iso.hom_inv_id] at loop
    have t := congrArg (fun f => R.coeff o (e.inv ≫ f ≫ e.hom)) loop
    simpa only [Linear.smul_comp, Linear.comp_smul,Category.id_comp,Iso.inv_hom_id,
      R.coeff_smul_id] using t
  rw [w] at s
  have p := congrArg (fun f => R.coeff i ((λ_ X).inv ≫ f ≫ (ρ_ X).hom)) s
  simpa only [X,Linear.smul_comp,Linear.comp_smul,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    R.coeff_smul_id,R.coeff_id] using p

end FSymbol.Realization
