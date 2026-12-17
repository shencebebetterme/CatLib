/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:39:31 +08:00
-/
module

public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.Frobenius.FiberRigidity
public import CatLib.FusionCategory.InvertibleSummand
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.FusionCategory.Witt.ChargeRank
public import CatLib.FusionCategory.Witt.Extension
public import CatLib.FusionCategory.Witt.FermionAnisotropy
public import CatLib.Models.WZW.SymplecticFour.AdjointIso
public import CatLib.Models.WZW.SymplecticFour.Extension
public import CatLib.Models.WZW.SymplecticFour.SimpleCurrent

/-! # Proper condensations of the simple-current extension of `W(sp₆,4)`

Lifting a connected étale algebra from the local category gives a
twist-free object in the ambient category. Its support consists of two
orbits of the simple current, with multiplicities `1` and `n`. A proper
extension forces `n ≥ 1`, and nontriviality of the local charge rules out
`n ≥ 2`. Thus every proper condensation has the adjoint branching object.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
attribute [local instance] Abelian.hasFiniteBiproducts regular
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {A : S} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (u : T ⟶ A) [IsMonHom u]

private def mult (A : S) (i : Label) := Module.finrank ℂ ((labels i).rep ⟶ A)

include ha in
private theorem mult_vacuum : mult A empty = 1 := by
  change Module.finrank ℂ ((labels empty).rep ⟶ A) = 1
  rw [labels_empty]
  exact (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl A)).finrank_eq.trans ha.2

include ha in
private theorem supported (i : Label) (h : mult A i ≠ 0) :
    i = empty ∨ i = rectangle ∨ i = adjointWeight ∨ i = adjointComplement :=
  etale_support A ha i h

include ha u in
private theorem mult_flip (i : Label) : mult A i = mult A (flip i) := by
  let := regular_etale.splitMono u ha.not_isZero
  let j := (biprod.inr : J.rep ⟶ T) ≫ u
  have nz : j ≠ 0 := by
    intro z
    have eq : (biprod.inr : J.rep ⟶ T) = 0 := (cancel_mono u).mp (z.trans (zero_comp ..).symm)
    exact id_nonzero J.rep (by
      rw [← biprod.inr_snd (X := 𝟙_ S), eq, zero_comp])
  exact ha.finrank_invertible_summand J_invertible nz (J_tensor i).some

include ha u in
private theorem fpDim_extension :
    fusionFPDim ℂ A = 2 + 2 * (mult A adjointWeight : ℝ) * dim adjointWeight := by
  let := SimpleClass.fintype ℂ S
  let t : Finset Label := {empty, rectangle, adjointWeight, adjointComplement}
  have v := mult_vacuum ha
  have w := (mult_flip ha u empty).symm.trans v
  rw [flip_empty] at w
  have b : mult A adjointComplement = mult A adjointWeight :=
    (mult_flip ha u adjointWeight).symm
  have c : dim adjointComplement = dim adjointWeight := dim_flip _
  have d : dim rectangle = 1 := J_fpDim
  rw [fusionFPDim_sum_simples, ← Equiv.sum_comp labels]
  change (∑ i : Label, (mult A i : ℝ) * dim i) = _
  rw [← Finset.sum_subset (Finset.subset_univ t) (by
    intro i _ hi
    have hz : mult A i = 0 := by
      by_contra hn
      exact hi (by simpa [t] using supported ha i hn)
    simp [hz])]
  unfold t
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, v, w, b, c, d, dim_empty, Nat.cast_one]
  ring

private theorem root_eq : globalRoot = 4 + 4 * dim adjointWeight := by
  rw [globalRoot, adjointWeight_fpDim]
  linear_combination 8 * xy

private theorem large : 2 < dim adjointWeight :=
  two_lt_fpDim (labels adjointWeight)
    (by rw [← labels_empty]; exact labels.injective.ne (by decide))
    (labels.injective.ne (show adjointWeight ≠ rectangle by decide))

private theorem only_one {x d : ℝ} {n : ℕ} (hd : 2 < d)
    (e : x = 2 + 2 * n * d) (low : 4 ≤ x) (high : 2 * x ^ 2 ≤ (4 + 4 * d) ^ 2) :
    n = 1 := by
  have pos : n ≠ 0 := by
    intro z
    rw [z, Nat.cast_zero, mul_zero, zero_mul, add_zero] at e
    linarith
  by_contra ne
  have hn : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have b : 2 + 4 * d ≤ x := by nlinarith
  have c : (2 + 4 * d) ^ 2 ≤ x ^ 2 := by gcongr
  nlinarith

include ha u in
/-- Every connected étale extension of `T` of dimension at least four
has exactly the four prescribed summands, each with multiplicity one. -/
theorem extension_iso_adjointCarrier (low : 4 ≤ fusionFPDim ℂ A) :
    Nonempty (A ≅ adjointCarrier) := by
  let := SimpleClass.fintype ℂ S
  have charge : multiplicativeCentralCharge (RibbonCategory.ribbon (C := S)) ≠ 1 :=
    S_charge.trans_ne (ζ_primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have high : 2 * fusionFPDim ℂ A ^ 2 ≤ fusionGlobalFPDim (C := S) ℂ :=
    two_le_local_globalFPDim_of_charge_ne_one (X := ambient) S_positive charge A ha
  rw [S_globalFPDim, root_eq] at high
  have one := only_one large (fpDim_extension ha u) low high
  apply iso_adjointCarrier_of_finrank
  intro i
  change mult A i = _
  split
  · rename_i h
    rcases h with rfl | rfl | rfl | rfl
    · exact mult_vacuum ha
    · rw [← flip_empty, ← mult_flip ha u, mult_vacuum ha]
    · exact one
    · exact (mult_flip ha u adjointWeight).symm.trans one
  · rename_i h
    by_contra ne
    exact h (supported ha i ne)

include ha u in
/-- A proper connected étale extension of the order-two regular algebra
has the adjoint branching object. The new summands occur in a pair. -/
theorem extension_iso_of_proper (h : ¬ IsIso u) : Nonempty (A ≅ adjointCarrier) := by
  have e := fpDim_extension ha u
  have pos : mult A adjointWeight ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero, mul_zero, zero_mul, add_zero] at e
    exact h (regular_etale.isIso_of_fpDim ha u ((regular_fpDim (Iso.refl T)).trans e.symm))
  have n : 1 ≤ (mult A adjointWeight : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr pos
  exact extension_iso_adjointCarrier ha u (by nlinarith [large])

open MonObj in
/-- To realize the adjoint algebra it is enough to give a connected
commutative extension of `T` in which the weight `210` participates in
one nonzero product into the vacuum. No separability or simplicity of
the proposed extension is required. -/
theorem adjoint_etale_of_product {B Y : S} [MonObj B] [IsCommMonObj B]
    (hc : Module.finrank ℂ (𝟙_ S ⟶ B) = 1) (j : T ⟶ B) [IsMonHom j]
    (f : (labels adjointWeight).rep ⟶ B) (g : Y ⟶ B)
    (v : 𝟙_ S ⟶ (labels adjointWeight).rep ⊗ Y)
    (hv : v ≫ (f ⊗ₘ g) ≫ μ[B] ≠ 0) :
    ∃ (_ : MonObj adjointCarrier), IsConnectedEtaleAlgebraObject ℂ adjointCarrier := by
  have nz : 𝟙 B ≠ 0 := by
    intro z
    exact hv (by rw [← Category.comp_id μ[B], z, comp_zero, comp_zero, comp_zero])
  obtain ⟨Q, q, ep, mq, hq⟩ := Frobenius.exists_etale_quotient ℂ B nz
  have surv := Frobenius.FullFiber.survives_of_product hc f g v hv q hq.2
  have pos : 0 < mult Q.X adjointWeight :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,surv⟩
  have bound : 4 ≤ fusionFPDim ℂ Q.X := by
    rw [fpDim_extension hq (j ≫ q)]
    have h : 1 ≤ (mult Q.X adjointWeight : ℝ) := by exact_mod_cast pos
    nlinarith [large]
  obtain ⟨e⟩ := extension_iso_adjointCarrier hq (j ≫ q) bound
  let := MonObj.ofIso e
  exact ⟨_, hq.of_iso e⟩

/-- A single proper condensation of `E` supplies a connected étale
algebra in `S` on the specified adjoint branching object up to isomorphism. -/
theorem exists_adjoint_of_not_anisotropic (h : ¬ IsCompletelyAnisotropic ℂ E.C) :
    ∃ A : S, ∃ (_ : MonObj A), IsConnectedEtaleAlgebraObject ℂ A ∧
      Nonempty (A ≅ adjointCarrier) := by
  obtain ⟨A, a, ha, ⟨u, hu⟩, low⟩ := LocalModules.exists_nontrivial_extension T regular_etale h
  rw [regular_fpDim (Iso.refl T)] at low
  exact ⟨A, a, ha, extension_iso_adjointCarrier ha u (by norm_num at low; exact low)⟩

/-- Transfer the extension to the prescribed carrier. -/
theorem adjoint_etale_of_not_anisotropic (h : ¬ IsCompletelyAnisotropic ℂ E.C) :
    ∃ (_ : MonObj adjointCarrier), IsConnectedEtaleAlgebraObject ℂ adjointCarrier := by
  obtain ⟨A, a, ha, ⟨e⟩⟩ := exists_adjoint_of_not_anisotropic h
  let := MonObj.ofIso e
  exact ⟨_, ha.of_iso e⟩

/-- For this model, the Ising Witt relation is equivalent to the
existence of any proper connected étale algebra in the local category. -/
theorem class_eq_ising_iff_not_anisotropic {σ : ℂ ≃+* ℂ} (hs : σ Ising.ζ = Ising.ζ ^ 3) :
    classOf E = classOf (Ising.model21 σ) ↔ ¬ IsCompletelyAnisotropic ℂ E.C := by
  constructor
  · intro e
    have w := (Ising.model21Data σ hs).fermionicFour (Ising.fermionModel21 σ)
    exact w.not_anisotropic_of_class_eq
      (Ising.ζ_primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide)) e E_invertible
  · intro h
    obtain ⟨a, ha⟩ := adjoint_etale_of_not_anisotropic h
    exact witt_E.trans (class_eq_ising_of_etale hs ha)

end CatLib.WZW.SymplecticFour
