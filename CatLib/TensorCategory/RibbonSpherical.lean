/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Sphericality of a ribbon structure: for the two-sided duals given by the braiding and the
twist, the left trace of an endomorphism is its right trace.
-/
public import CatLib.TensorCategory.RibbonDual.Properties

@[expose] public section
/-! # A ribbon structure is spherical -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [RightRigidCategory C] in
/-- For a twist `θ` and a right dual `X'` of `X`: the twist on `X'`, then the double braiding,
then the evaluation, is the inverse twist on `X` followed by the evaluation. -/
theorem IsTwist.whiskerRight_app_comp_monodromy_comp_evaluation (h : IsTwist θ) (X X' : C)
    [ExactPairing X X'] :
    θ.hom.app X' ▷ X ≫ Pivotal.monodromy X' X ≫ ε_ X X' = X' ◁ θ.inv.app X ≫ ε_ X X' := by
  have hnat : θ.hom.app (X' ⊗ X) ≫ ε_ X X' = ε_ X X' := by
    have := θ.hom.naturality (ε_ X X')
    rw [h.app_unit] at this
    simpa using this.symm
  rw [h X' X] at hnat
  exact Pivotal.whiskerRight_comp_monodromy_comp_evaluation X X' (θ.app X) (θ.hom.app X')
    (by simpa [Pivotal.monodromy, doubleBraiding] using hnat)

/-- For a twist `θ`, the trace of an endomorphism `g` of a right dual `X'` of `X` is the loop
through `X' ⊗ X` closed by the coevaluation of the twisted pairing `(X', X)` and the given
evaluation `X' ⊗ X ⟶ 𝟙`. -/
theorem IsTwist.ribbonTrace_eq_rightTrace_dual (h : IsTwist θ) (X X' : C) [ExactPairing X X']
    (g : X' ⟶ X') :
    ribbonTrace θ g = @Pivotal.rightTrace C _ _ X' X (Pivotal.twistedSwap X X' (θ.app X)) _ g := by
  let _ := Pivotal.twistedSwap X X' (θ.app X)
  have hcore := h.whiskerRight_app_comp_monodromy_comp_evaluation X X'
  dsimp only [Pivotal.monodromy] at hcore
  dsimp only [Pivotal.rightTrace]
  rw [Pivotal.twistedSwap_coevaluation]
  calc
    _ = (η_ X X' ≫ (β_ X' X).inv) ≫ (g ≫ θ.hom.app X') ▷ X ≫ (β_ X' X).hom ≫
          Pivotal.swapEvaluation X X' :=
      @ribbonTrace_eq_of_exactPairing C _ _ _ _ θ X' X (exactPairing_swap X X') _
    _ = (η_ X X' ≫ (β_ X' X).inv) ≫ g ▷ X ≫ (θ.hom.app X' ▷ X ≫ ((β_ X' X).hom ≫
          (β_ X X').hom) ≫ ε_ X X') := by
      simp [Pivotal.swapEvaluation]
    _ = (η_ X X' ≫ (β_ X' X).inv) ≫ (g ▷ X ≫ X' ◁ θ.inv.app X) ≫ ε_ X X' := by
      rw [hcore]; simp
    _ = _ := by
      rw [← whisker_exchange]; simp

/-- A ribbon structure is spherical: for the two-sided dual `X'` of `X` given by the braiding
and the twist, the left trace of an endomorphism of `X` is its trace. -/
theorem IsRibbon.leftTrace_eq_ribbonTrace (h : IsRibbon θ) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) :
    @Pivotal.leftTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (θ.app X)) f = ribbonTrace θ f := by
  let _ := Pivotal.twistedSwap X X' (θ.app X)
  rw [← Pivotal.rightTrace_rightMate X X' f, ← h.1.ribbonTrace_eq_rightTrace_dual X X',
    ribbonTrace_rightMate h]

/-- A ribbon structure is spherical: for the two-sided dual `X'` of `X` given by the braiding
and the twist, the left and the right trace of an endomorphism of `X` agree. -/
theorem IsRibbon.leftTrace_eq_rightTrace (h : IsRibbon θ) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) :
    @Pivotal.leftTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (θ.app X)) f =
      @Pivotal.rightTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (θ.app X)) f := by
  rw [h.leftTrace_eq_ribbonTrace, ribbonTrace_eq_rightTrace_of_exactPairing θ X X']

/-- For a ribbon structure, the left dimension of `X`, computed with the chosen dual and the
twisted pairing, is the dimension of `X`. -/
theorem IsRibbon.leftTrace_id (h : IsRibbon θ) (X : C) :
    @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) = ribbonDim θ X :=
  h.leftTrace_eq_ribbonTrace X Xᘁ (𝟙 X)

end CatLib.TensorCategory
