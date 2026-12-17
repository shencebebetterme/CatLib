/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:33:51 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Witt.LocalPositivity
public import CatLib.FusionCategory.Witt.ProductPositivity

/-! # The positive central charge is a Witt invariant

If `[X] = [Y]`, the product `X ⊠ Yʳᵉᵛ` is a Drinfeld center `Z(B)`. Positive
ribbons on the factors imply pseudo-unitarity of this product and hence of
`B`. Thus the center has phase one, and `ξ(X) = ξ(Y)`. See Davydov, Müger,
Nikshych and Ostrik, *The Witt group of non-degenerate braided fusion
categories*, Lemma 5.27.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {X Y : Model ℂ} [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C}

/-- Equal Witt classes have the same positive multiplicative central charge,
with no auxiliary positivity assumption on a witness to Witt equivalence. -/
theorem charge_eq_of_class_eq (e : classOf X = classOf Y)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) :
    multiplicativeCentralCharge r = multiplicativeCentralCharge s := by
  obtain ⟨B,c,f,⟨p⟩⟩ := (class_eq_iff_commonCenter X Y).mp e
  have hx : IsPseudoUnitary X.C := pseudoUnitary_iff_positiveRibbon.mpr ⟨r,hr⟩
  have hy : IsPseudoUnitary Y.C := pseudoUnitary_iff_positiveRibbon.mpr ⟨s,hs⟩
  have hb : IsPseudoUnitary B := (pseudoUnitary_center_iff B).mp (p.pseudoUnitary hx hy)
  exact charge_eq_of_center_product hb p hr hs

/-- The phase of a Witt-trivial category is one. Indeed, for `[X] = 0`,
multiplicativity and invariance give `ξ(X)² = ξ(X)`. -/
theorem charge_eq_one_of_class_zero (e : classOf X = 0) (hr : PositiveRibbon r) :
    multiplicativeCentralCharge r = 1 := by
  suffices ∀ Z : Model ℂ, Product X X Z → multiplicativeCentralCharge r = 1 from
    this _ (X.tensorProduct X)
  intro Z p
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Z.C)
  let := Fintype.ofFinite (SimpleClass Z.C)
  have hx : IsPseudoUnitary X.C := pseudoUnitary_iff_positiveRibbon.mpr ⟨r,hr⟩
  obtain ⟨t,ht⟩ := pseudoUnitary_iff_positiveRibbon.mp (p.pseudoUnitary hx hx)
  have eq : classOf Z = classOf X := p.add.symm.trans (by rw [e,add_zero])
  have nz : multiplicativeCentralCharge r ≠ 0 := norm_ne_zero_iff.mp (by
    rw [multiplicativeCentralCharge_norm r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)]
    exact one_ne_zero)
  exact mul_left_cancel₀ nz ((p.charge_mul hr hr ht).symm.trans
    ((charge_eq_of_class_eq eq ht hr).trans (mul_one _).symm))

/-- Condensing a connected étale algebra preserves the central charge of
positive ribbons, `ξ(X_A⁰) = ξ(X)`. -/
theorem charge_eq_of_condensation (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    [Fintype (SimpleClass (LocalModules A))] (hr : PositiveRibbon r) :
    letI := LocalModules.braidedFusion ℂ A h
    ∀ {t : RibbonStructure (LocalModules A)}, PositiveRibbon t →
      multiplicativeCentralCharge r = multiplicativeCentralCharge t := by
  let := LocalModules.braidedFusion ℂ A h
  intro t ht
  exact charge_eq_of_class_eq (condensation X A h) hr ht

/-- The inherited ribbon has exactly the original central charge. Only the
ambient positivity hypothesis is needed. -/
theorem charge_local (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    [Fintype (SimpleClass (LocalModules A))] (hr : PositiveRibbon r) :
    letI := LocalModules.braidedFusion ℂ A h
    multiplicativeCentralCharge (LocalModules.ribbon ℂ A h r (hr.twist_eq_id h)) =
      multiplicativeCentralCharge r :=
  (charge_eq_of_condensation A h hr (LocalModules.positiveRibbon A h hr)).symm

/-- If `X` is nondegenerate and pseudo-unitary, then the tensor category
of all right modules is pseudo-unitary. This follows by applying
the center criterion to `Z(X_A) ≃ Xʳᵉᵛ ⊠ X_A⁰`. -/
theorem Model.pseudoUnitary_rightModules (X : Model ℂ) (A : X.C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) (pu : IsPseudoUnitary X.C) :
    letI := h.1.1
    letI := RightModules.rigid ℂ A h.1.2
    letI := RightModules.fusion ℂ A h
    IsPseudoUnitary (RightModules A) := by
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  exact (pseudoUnitary_center_iff (RightModules A)).mp
    ((X.condensationProduct A h).pseudoUnitary pu (LocalModules.pseudoUnitary A h pu))

end CatLib.Witt
