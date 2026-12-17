/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Witt
public import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Quarter
public import CatLib.Models.WZW.SymplecticFour.SpinExtension
public import CatLib.Models.WZW.SymplecticFour.Branching
public import CatLib.NumberTheory.CyclotomicProjection

/-! # The symplectic example in Theorem 2.1

We take the local modules over the regular algebra of the order-two
simple current of `W(sp₆,4)` and form the indicated Deligne product.
The diagonal fermion calculation proves the block-diagonal Witt identity.
The spin operator gives a connected étale algebra on the adjoint branching
object. Its local category supplies the other Witt identity, yielding a
center realization of the product for every allowed field automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinWangZheng
open CategoryTheory MonoidalCategory FusionCenter Witt WZW.SymplecticFour
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- The field automorphisms needed in §2 exist. -/
theorem exists_gamma : ∃ σ : ℂ ≃+* ℂ, σ Ising.ζ = Ising.ζ ^ 3 := by
  obtain ⟨σ,h⟩ := CyclotomicProjection.power_automorphism (N := 16) (k := 3)
    (by decide) (by decide)
  exact ⟨σ.toRingEquiv, h _ Ising.ζ_primitive.pow_eq_one⟩

/-- The specific category `(E^σ)⊠³ ⊠ Eʳᵉᵛ` of Theorem 2.1. -/
def D (σ : ℂ ≃+* ℂ) : Model ℂ := exampleModel E σ

variable {σ : ℂ ≃+* ℂ}

/-- The normalized charge of `E` is computed on `S` by the Weyl label sum,
independently of the conformal embeddings. -/
theorem E_charge : SphericalChargeWithTrivialInvertibles E (Ising.ζ ^ 5) := by
  let := SimpleClass.fintype ℂ S
  have h := SphericalChargeWithTrivialInvertibles.of_positive witt_E E_invertible
    E_positive S_positive
  exact S_charge ▸ h

/-- In this example the categorical dimension signature is positive for
every automorphism of the field of complex numbers. -/
theorem E_signature (τ : ℂ ≃+* ℂ) : (E.conjugate τ).dimRoot = τ E.dimRoot :=
  dimRoot_conjugate_of_class_eq τ witt_E (S_signature τ)

/-- The Deligne product has no nontrivial invertibles, and carries a
spherical structure of charge `−1`. -/
theorem D_charge (hs : σ Ising.ζ = Ising.ζ ^ 3) :
    SphericalChargeWithTrivialInvertibles (D σ) (-1) := by
  have g := E_charge.conjugate σ (E_signature σ)
  have h := ((g.tensor g).tensor g).tensor E_charge.reverse
  rw [charge_phase Ising.ζ_primitive hs] at h
  exact h

/-- The uniqueness and charge assertions of Theorem 2.1, without any
hypothesis about the Witt class of the WZW category. -/
theorem theorem_2_1_charge (hs : σ Ising.ζ = Ising.ζ ^ 3) :
    ∃ j : PivotalStructure (D σ).C, (∀ p : PivotalStructure (D σ).C, p = j) ∧
      j.IsSpherical ∧ pivotalCentralCharge j = -1 := by
  obtain ⟨j,hj⟩ := (D_charge hs).spherical
  exact ⟨j, fun p => (D_charge hs).unique.elim p j, hj⟩

/-- The nonpivotality assertion applies to every realization of the
specified Deligne product as a braided center. -/
theorem theorem_2_1_no_pivot (hs : σ Ising.ζ = Ising.ζ ^ 3)
    {C : Type*} [Category* C] [FusionCategory ℂ C] (e : CenterEquivalence C (D σ)) :
    ¬ AdmitsPivotalStructure C :=
  corollary_1_2 ((D_charge hs).charge_ne_one (by norm_num)) e

/-- Theorem 2.1 from the adjoint Witt identity alone. The block-diagonal
identity follows by condensing pairs of fermions in the Ising models. -/
theorem theorem_2_1_of_adjoint_class (hs : σ Ising.ζ = Ising.ζ ^ 3)
    (adjoint : classOf ambient = classOf (Ising.model21 σ)) : CenterObstruction (D σ) :=
  centerObstruction_of_witt_zero
    (exampleModel_zero (witt_E.trans adjoint) (Ising.model21_class σ hs) rfl) (D_charge hs)

/-- Any connected étale algebra with the vacuum branching multiplicities
gives the same conclusion. The multiplicities are computed from the
positive roots in `Branching.vacuum_eq`. -/
theorem theorem_2_1_of_vacuum_branching (hs : σ Ising.ζ = Ising.ζ ^ 3)
    (A : S) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (branch : ∀ a : Label, Module.finrank ℂ ((labels a).rep ⟶ A) =
      Branching.vacuum.count (Branching.coordinates a)) : CenterObstruction (D σ) := by
  obtain ⟨m,h⟩ := Branching.etale_on_carrier_iff.mpr ⟨A, _, ha, branch⟩
  exact theorem_2_1_of_adjoint_class hs (class_eq_ising_of_etale hs h)

/-- It also suffices to produce any nontrivial connected étale algebra
in the local category. Its lift has the required multiplicities. -/
theorem theorem_2_1_of_not_anisotropic (hs : σ Ising.ζ = Ising.ζ ^ 3)
    (h : ¬ IsCompletelyAnisotropic ℂ E.C) : CenterObstruction (D σ) :=
  theorem_2_1_of_adjoint_class hs
    (witt_E.symm.trans ((class_eq_ising_iff_not_anisotropic hs).mpr h))

/-- A commutative multiplication on the four specified summands with simple
regular module suffices for all conclusions of Theorem 2.1. -/
theorem theorem_2_1_of_adjoint_algebra (hs : σ Ising.ζ = Ising.ζ ^ 3)
    [MonObj adjointCarrier] [IsCommMonObj adjointCarrier]
    [Simple (RightModules.regular adjointCarrier)] : CenterObstruction (D σ) :=
  theorem_2_1_of_vacuum_branching hs adjointCarrier adjointCarrier_etale Branching.multiplicity

/-- Corollary 3.2 from the center obstruction. The witness is the order-four
cover of a category realizing the center. -/
theorem corollary_3_2_of_obstruction {X : Model ℂ} (h : CenterObstruction X) :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : PivotalFusionCategory ℂ P),
      ¬ AdmitsSphericalStructure P := by
  obtain ⟨C,c,f,⟨e⟩⟩ := h.center
  exact nonspherical_of_nonpivotal (h.no_pivot e)

/-- Corollary 3.2 from the multiplication on the adjoint branching object.
The field automorphism is supplied by cyclotomic theory. -/
theorem corollary_3_2_of_adjoint_algebra
    [MonObj adjointCarrier] [IsCommMonObj adjointCarrier]
    [Simple (RightModules.regular adjointCarrier)] :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : PivotalFusionCategory ℂ P),
      ¬ AdmitsSphericalStructure P := by
  obtain ⟨σ,hs⟩ := exists_gamma
  exact corollary_3_2_of_obstruction (theorem_2_1_of_adjoint_algebra hs)

/-- Corollary 3.2 from any proper condensation of `E`. -/
theorem corollary_3_2_of_not_anisotropic (h : ¬ IsCompletelyAnisotropic ℂ E.C) :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : PivotalFusionCategory ℂ P),
      ¬ AdmitsSphericalStructure P := by
  obtain ⟨σ,hs⟩ := exists_gamma
  exact corollary_3_2_of_obstruction (theorem_2_1_of_not_anisotropic hs h)

/-- Theorem 2.1. The specified product is a braided center. Its unique pivot
is spherical with charge −1, and no fusion category realizing this center
admits a pivotal structure. -/
theorem theorem_2_1 (hs : σ Ising.ζ = Ising.ζ ^ 3) : CenterObstruction (D σ) :=
  theorem_2_1_of_adjoint_class hs (WZW.SymplecticFour.class_eq_ising hs)

/-- Theorem 2.1 with the automorphism supplied by cyclotomic theory. -/
theorem theorem_2_1_exists :
    ∃ σ : ℂ ≃+* ℂ, σ Ising.ζ = Ising.ζ ^ 3 ∧ CenterObstruction (D σ) := by
  obtain ⟨σ,hs⟩ := exists_gamma
  exact ⟨σ,hs,theorem_2_1 hs⟩

/-- Corollary 3.2. The order-four cover of a realization of the center in
Theorem 2.1 is pivotal and admits no spherical structure. -/
theorem corollary_3_2 :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : PivotalFusionCategory ℂ P),
      ¬ AdmitsSphericalStructure P := by
  obtain ⟨σ,_,h⟩ := theorem_2_1_exists
  exact corollary_3_2_of_obstruction h

end CatLib.LinWangZheng
