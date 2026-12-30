/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:21:20 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Vacuum
public import CatLib.FusionCategory.FSymbol.RibbonOfSymbols
public import CatLib.Modular.PositiveTwist

/-! # The positive twist in a self-dual vacuum channel -/

@[expose] public section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k S : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {C : Type*} [Category* C]

section
variable [FusionCategory k C] [BraidedCategory C]
    (P : Realization k C N) {o : S} (e : 𝟙_ C ≅ P.X o)
    (i : S) [ExactPairing (P.X i) (P.X i)]

include e in
/-- A cup in the vacuum channel is an eigenvector of the self-crossing. -/
theorem coevaluation_braiding :
    η_ (P.X i) (P.X i) ≫ (β_ (P.X i) (P.X i)).hom =
      P.rSymbol i i o • η_ (P.X i) (P.X i) := by
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc,Linear.comp_smul]
  rw [P.eq_coeff_smul_v (e.inv ≫ η_ (P.X i) (P.X i)),Linear.smul_comp,P.v_braiding,smul_comm]
end

variable [BraidedFusionCategory ℂ C] (P : Realization ℂ C N)
    {o : S} {e : 𝟙_ C ≅ P.X o}

/-- A closed crossing computes the positive twist directly from the two
vacuum coefficients, even for a non-canonical exact pairing. -/
theorem positive_twist_vacuum (u : P.IsUnital o e) (g : P.Generates)
    (i : S) [ExactPairing (P.X i) (P.X i)] (v : N i i o)
    {r : RibbonStructure C} (h : PositiveRibbon r) :
    P.twist r.toBraidingTwist i * P.rSymbol i i o =
      (fusionFPDim ℂ (P.X i) : ℂ) * P.fSymbol i i i i o o := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := P.simple g i
  let X := P.X i
  let c := η_ (P.X i) (P.X i) ≫ ε_ (P.X i) (P.X i)
  have t := P.twist_app g r.toBraidingTwist i
  have a := scalar_twist_closure r X X t
  have loop : c = endScalar ℂ c • 𝟙 (𝟙_ C) := (HasScalarEnd.smul_id c).symm
  have m := P.loop_mul_vacuum u i v loop
  unfold X at a
  unfold c at loop
  rw [h.dimension,crossingClosure,← Category.assoc,P.coevaluation_braiding e i,Linear.smul_comp,
    loop,smul_smul,smul_smul] at a
  have z := smul_left_injective ℂ (id_nonzero (𝟙_ C)) a
  rw [← z,mul_assoc,mul_assoc,m, mul_one]

/-- Naturality detects the only eigenvalue that can contribute to an
object on which the twist is trivial. -/
theorem twist_eq_one_of_hom (g : P.Generates) (t : BraidingTwist C)
    {B : C} (ht : t.θ.hom.app B = 𝟙 B) {i : S} (f : P.X i ⟶ B) (hf : f ≠ 0) :
    P.twist t i = 1 := by
  have q : f ≫ t.θ.hom.app B = t.θ.hom.app (P.X i) ≫ f := t.θ.hom.naturality f
  rw [ht,P.twist_app g,Linear.smul_comp] at q
  erw [Category.id_comp, Category.comp_id] at q
  apply smul_left_injective ℂ hf
  exact q.symm.trans (one_smul ℂ f).symm

end FSymbol.Realization
