module

public import papers.PivotalAndSpherical.Witt
public import papers.PivotalAndSpherical.Quarter
public import CatLib.Models.WZW.SymplecticFour.Charge
public import CatLib.Models.Ising.Witt
public import CatLib.NumberTheory.CyclotomicProjection

/-! # The symplectic example in Theorem 2.1

We take the local modules over the regular algebra of the order-two
simple current of `W(sp₆,4)` and form the indicated Deligne product.
The two comparison models are braided Ising categories, chosen so that
the second is the scalar conjugate of the first.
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

/-- Theorem 2.1 reduced to the two Witt identities for conformal extensions.
Here `ambient` is CatLib's type `C₃` quantum-group model at level four. -/
theorem theorem_2_1_of_embeddings (hs : σ Ising.ζ = Ising.ζ ^ 3)
    (adjoint : classOf ambient = classOf (Ising.model21 σ))
    (block : classOf (Ising.model21 σ) = 3 • classOf (Ising.model7 σ)) :
    CenterObstruction (D σ) :=
  centerObstruction_of_witt_zero (exampleModel_zero (witt_E.trans adjoint) block rfl) (D_charge hs)

/-- Corollary 3.2 from the center obstruction. The witness is the order-four
cover of a category realizing the center. -/
theorem corollary_3_2_of_obstruction {X : Model ℂ} (h : CenterObstruction X) :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : PivotalFusionCategory ℂ P),
      ¬ AdmitsSphericalStructure P := by
  obtain ⟨C,c,f,⟨e⟩⟩ := h.center
  exact nonspherical_of_nonpivotal (h.no_pivot e)

/-- Apply the same construction to the two stated conformal Witt identities. -/
theorem corollary_3_2_of_embeddings (hs : σ Ising.ζ = Ising.ζ ^ 3)
    (adjoint : classOf ambient = classOf (Ising.model21 σ))
    (block : classOf (Ising.model21 σ) = 3 • classOf (Ising.model7 σ)) :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : PivotalFusionCategory ℂ P),
      ¬ AdmitsSphericalStructure P :=
  corollary_3_2_of_obstruction (theorem_2_1_of_embeddings hs adjoint block)

end CatLib.LinWangZheng
