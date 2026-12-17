/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.Indicators.IndicatorDiagonal
public import CatLib.Classification.RankTwo.Exhaustion
public import CatLib.TensorCategory.Ribbon.TwistConjugation

/-! # Passing from the inverse indicator to rank-two exclusion

The two possible dimensions of the rank-two nonunit simple are real. As the
central twist eigenvalues have finite order, taking complex conjugates
interchanges the two twist moments on every central object.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Limits
open CatLib

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]

attribute [local instance] Abelian.hasFiniteBiproducts

export CatLib.FusionCenter (conj_twistTrace_of_real_dimensions)

private theorem real_of_quadratic (n : ℕ) (d : ℂ) (hd : d ^ 2 = 1 + (n : ℂ) * d) :
    starRingEnd ℂ d = d := by
  have hre := congrArg Complex.re hd
  have him := congrArg Complex.im hd
  simp [pow_two, Complex.mul_re] at hre
  simp [pow_two, Complex.mul_im] at him
  have hi : d.im = 0 := by
    by_contra hn
    have he : (2 * d.re - n) * d.im = 0 := by linarith
    have := (mul_eq_zero.mp he).resolve_right hn
    nlinarith [sq_nonneg d.re, sq_nonneg d.im]
  exact Complex.ext (by simp) (by simp [hi])

/-- In the rank-two center, the inverse twist moment is the conjugate of the
positive twist moment. -/
theorem Presentation.conj_twistTrace (P : Presentation ℂ C) (p : PivotalStructure C)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (ho : ∀ b : SimpleClass (Center C), IsOfFinOrder (End.of (r.θ.hom.app b.rep))) (Z : Center C) :
    starRingEnd ℂ (ribbonTrace ℂ r Z (r.θ.hom.app Z)) = ribbonTrace ℂ r Z (r.θ.inv.app Z) := by
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  have hu : pivotalDimension ℂ p (𝟙_ C) = 1 :=
    (centerDimension_eq_pivotalDimension p r ht (𝟙_ (Center C))).symm.trans (ribbonTrace_tensorUnit ℂ r)
  have hreal (b : SimpleClass (Center C)) :
      starRingEnd ℂ (ribbonTrace ℂ r b.rep (𝟙 b.rep)) = ribbonTrace ℂ r b.rep (𝟙 b.rep) := by
    rw [centerDimension_eq_pivotalDimension p r ht, P.pivotalDimension_eq ℂ p hu, map_add, map_mul,
      map_natCast, map_natCast, real_of_quadratic P.n _ (P.pivotalDimension_quadratic p hu)]
  exact conj_twistTrace_of_real_dimensions r ho hreal Z

/-- The first-indicator hypothesis of rank-two exclusion reduces to a single
closed crossing on the explicit nonunit summand of the induction end. -/
theorem classification_of_diagonal_crossing (hr : Fintype.card (SimpleClass C) = 2)
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (ho : ∀ b : SimpleClass (Center C), IsOfFinOrder (End.of (r.θ.hom.app b.rep)))
    (hblock : ∀ x : SimpleClass C, x ≠ fusionUnitClass ℂ →
      let W := fun i : SimpleClass C => (i.rep ⊗ x.rep) ⊗ i.repᘁ
      η_ (W x) ((W x)ᘁ) ≫ biproduct.ι W x ▷ ((W x)ᘁ : C) ≫
        (endCrossingIso ℂ ((W x)ᘁ : C) x.rep).hom ≫ ((W x)ᘁ : C) ◁ biproduct.π W x ≫
        ε_ (W x) ((W x)ᘁ) = 0) :
    ∃ (x : SimpleClass C) (n : ℕ) (e : K n ≃+* GrothendieckRing C),
      n ≤ 1 ∧ x ≠ fusionUnitClass ℂ ∧ e QuadraticAlgebra.omega = GrothendieckRing.of x.rep := by
  apply classification_of_central_twists hr p r ht ho
  intro x hx
  obtain ⟨P⟩ := nonempty_presentation ℂ C hr
  obtain rfl := (P.labels x).resolve_left hx
  let Z := centralInductionObj ℂ P.x.rep
  let W := fun i : SimpleClass C => (i.rep ⊗ P.x.rep) ⊗ i.repᘁ
  have hc := P.conj_twistTrace p r ht ho Z
  have h := (induction_inverseTrace_nonunit_block ℂ p r ht P).trans
    (centerDrinfeld_block Z (biproduct.ι W P.x) (biproduct.π W P.x))
  have hz' : (r.trace (r.θ.inv.app Z)).asHom.f = 0 := h.trans (hblock P.x hx)
  have hz : r.trace (r.θ.inv.app Z) = 0 := End.ext (Center.ext _ _ hz')
  have hin : ribbonTrace ℂ r Z (r.θ.inv.app Z) = 0 :=
    (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm hz).trans (map_zero _)
  have hout : ribbonTrace ℂ r Z (r.θ.hom.app Z) = 0 :=
    (starRingEnd ℂ).injective ((hc.trans hin).trans (map_zero _).symm)
  exact (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm.injective
    (hout.trans (map_zero _).symm)

end CatLib.RankTwo
