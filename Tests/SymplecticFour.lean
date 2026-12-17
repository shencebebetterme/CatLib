/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:29:13 +08:00
-/
import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Symplectic

open CategoryTheory CatLib WZW.SymplecticFour

example : AdmitsSphericalStructure E.C :=
  ⟨ribbon.toBraidingTwist.toPivotal, ribbon.isSpherical⟩

example (p q : PivotalStructure E.C) : p = q := E_unique.elim p q

open CatLib.LinWangZheng

example : ∃ σ : ℂ ≃+* ℂ, σ Ising.ζ = Ising.ζ ^ 3 ∧
    ∃ j : PivotalStructure (D σ).C, (∀ p : PivotalStructure (D σ).C, p = j) ∧
      j.IsSpherical ∧ FusionCenter.pivotalCentralCharge j = -1 := by
  obtain ⟨σ,hs⟩ := exists_gamma
  exact ⟨σ,hs,theorem_2_1_charge hs⟩

example (A : S) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (h : ∀ a : Label, Module.finrank ℂ ((labels a).rep ⟶ A) =
      Branching.vacuum.count (Branching.coordinates a)) :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : PivotalFusionCategory ℂ P),
      ¬ AdmitsSphericalStructure P := by
  obtain ⟨σ,hs⟩ := exists_gamma
  exact corollary_3_2_of_obstruction (theorem_2_1_of_vacuum_branching hs A ha h)

-- An arbitrary connected extension of T may be tested on just one product.
open MonoidalCategory MonObj in
attribute [local instance] regular in
example {B Y : S} [MonObj B] [IsCommMonObj B]
    (hc : Module.finrank ℂ (𝟙_ S ⟶ B) = 1) (j : T ⟶ B) [IsMonHom j]
    (f : (labels adjointWeight).rep ⟶ B) (g : Y ⟶ B)
    (v : 𝟙_ S ⟶ (labels adjointWeight).rep ⊗ Y)
    (hv : v ≫ (f ⊗ₘ g) ≫ μ[B] ≠ 0)
    {σ : ℂ ≃+* ℂ} (hs : σ Ising.ζ = Ising.ζ ^ 3) :
    CenterObstruction (D σ) := by
  obtain ⟨m,h⟩ := adjoint_etale_of_product hc j f g v hv
  exact theorem_2_1_of_vacuum_branching hs adjointCarrier h Branching.multiplicity

-- No multiplication, branching or Witt hypothesis is supplied by the client.
example : ∃ (_ : MonObj adjointCarrier), IsConnectedEtaleAlgebraObject ℂ adjointCarrier :=
  ⟨adjointAlgebra, adjointAlgebra_etale⟩

example : ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
    ¬ AdmitsPivotalStructure C := by
  obtain ⟨_,_,h⟩ := theorem_2_1_exists
  obtain ⟨C,c,t,⟨e⟩⟩ := h.center
  exact ⟨C,c,t,h.no_pivot e⟩

example : ∃ (P : Type 1) (_ : Category.{0} P) (_ : PivotalFusionCategory ℂ P),
    ¬ AdmitsSphericalStructure P := corollary_3_2

#print axioms Spin.spin_cross
#print axioms Spin.spectrum
#print axioms Spin.anti
#print axioms Spin.spin_quotient
#print axioms adjointAlgebra
#print axioms adjointAlgebra_etale
#print axioms class_eq_ising
#print axioms LinWangZheng.theorem_2_1
#print axioms LinWangZheng.theorem_2_1_exists
#print axioms LinWangZheng.corollary_3_2
#print axioms adjoint_etale_of_product
#print axioms J_tensor
#print axioms J_square
#print axioms J_self
#print axioms regular_etale
#print axioms witt_E
#print axioms E_invertible
#print axioms E_positive
#print axioms E_unique
#print axioms Ising.model21Data
#print axioms Ising.model7Data
#print axioms S_charge
#print axioms S_signature
#print axioms LinWangZheng.exists_gamma
#print axioms LinWangZheng.theorem_2_1_charge
#print axioms LinWangZheng.theorem_2_1_no_pivot
#print axioms Ising.model21_class
#print axioms Witt.fermionicFour_of_primitive
#print axioms Branching.vacuum_eq
#print axioms Branching.multiplicity
#print axioms Branching.etale_on_carrier_iff
#print axioms class_eq_ising_of_etale
#print axioms class_eq_ising_iff_not_anisotropic
#print axioms theorem_2_1_of_vacuum_branching
#print axioms theorem_2_1_of_not_anisotropic
#print axioms corollary_3_2_of_not_anisotropic
#print axioms LinWangZheng.theorem_2_1_of_adjoint_algebra
#print axioms LinWangZheng.corollary_3_2_of_adjoint_algebra
