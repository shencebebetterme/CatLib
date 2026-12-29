/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:12:32 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.InductionRows
public import CatLib.FusionCategory.Sphericalization.SignedMasses
public import CatLib.FusionCategory.Center.OrdinaryLine
public import CatLib.FusionCategory.Codegree.RowOrbit
public import CatLib.FusionCategory.Dimension.CodegreeDNumber

/-! # The ordinary Perron orbit on rational rows of the cover

An integral evaluation on the Perron column is positive and every
conjugate column has the same entry. The two twists of these columns
are trivial. Their total weight therefore bounds the diagonal of the row.
See S. Palcoux, hexagon 2611.00986v3, Lemma 6.1 and §6.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution SphericalCharacter Codegree
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
attribute [local instance] fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 880000

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "D" => Cover C
local notation "U" => (GrothendieckRing (D) →+* ℂ)
local notation "P" => coverPivotal C
local notation "S" => coverPivotal_spherical C
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "o" => (Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ))
local notation "O" => rowOrbit (d)
local notation "A" => centralClass (P) (S)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "Z" => negativeCentralInvolution C

variable [Fintype (SimpleClass (Cover C))]

theorem ordinaryRows_perron : ordinaryRows C (d) = o := by
  let W := SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C)))
  suffices (ordinaryRows C (d)).toIntLinearMap = (o).toIntLinearMap from
    RingHom.ext fun a => LinearMap.congr_fun this a
  apply (simpleBasis ℂ).ext
  intro i
  rw [simpleBasis_apply]
  change d (forgetGrothendieckRing C (GrothendieckRing.of i.rep)) = o (GrothendieckRing.of i.rep)
  rw [forgetGrothendieckRing_of,RingHom.comp_apply,RingHom.comp_apply,
    fusionFPCharacter_of,fusionFPCharacter_of]
  exact congrArg Complex.ofReal (fusionFPDim_map ℂ W
    (fun _ _ => Iso.refl _) (Iso.refl _) i.rep)

theorem cover_integer (χ : U) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ)
    (z : GrothendieckRing (D)) : ∃ m : ℤ, χ z = m := by
  obtain ⟨m,e⟩ := integer_of_fixed_complex (grothendieck_character_isIntegral χ z)
    (fun σ => DFunLike.congr_fun (rational σ) z)
  exact ⟨m,e.symm⟩

open TensorCategory.FrobeniusPerron in
theorem perron_integer (χ : U) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ) :
    ∃ m : ℤ, 0 < m ∧
      ∀ ψ ∈ O, χ (GrothendieckRing.of (A (ordinaryRows C ψ)).rep.1) = m := by
  obtain ⟨m,e⟩ := cover_integer C χ rational (GrothendieckRing.of (A (o)).rep.1)
  have recp := (line (P) (S) χ).reciprocity (S) (line (P) (S) (o))
  rw [cover_fp_codegree,e,RingHom.comp_apply,fusionFPCharacter_of,Complex.ofRealHom_eq_coe] at recp
  have real := congrArg Complex.re recp
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,
    Complex.intCast_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero] at real
  have dpos : 0 < fusionFPDim ℂ (A χ).rep.1 := by
    let := AdmitsFusion.ofExisting ℂ (D)
    refine one_pos.trans_le (one_le_FPdim ℂ _ fun zero => ?_)
    let := central_nontrivial (P) (S) χ
    obtain ⟨a,b,ne⟩ := exists_pair_ne (𝟙_ (D) ⟶ (centralObject (P) (S) χ).1)
    exact ne (zero.eq_of_tgt _ _)
  have mp : (0 : ℝ) < m := pos_of_mul_pos_left
    (real.symm ▸ mul_pos dpos (dualCodegree_positive χ) :
      0 < (m:ℝ) * (2 * (F))) (by have : 0 < (F) := fusionGlobalFPDim_pos; positivity)
  refine ⟨m,by exact_mod_cast mp,?_⟩
  intro ψ hψ
  obtain ⟨σ,rfl⟩ := (mem_rowOrbit _ _).mp hψ
  change χ (GrothendieckRing.of (A (σ.toRingHom.comp (ordinaryRows C (d)))).rep.1) = _
  rw [ordinaryRows_perron,rational_entry (S) χ rational]
  exact e

/-- The ordinary Perron orbit controls the diagonal. The equality clause uses
the vacuum paired against the row and its sign translate. -/
theorem perron_orbit_bound (χ : U) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ)
    {f : ℕ} (hf : dualCodegree χ = 2 * f) :
    ∃ m a : ℤ, 0 < m ∧
      χ (GrothendieckRing.of (A χ).rep.1) = a ∧
      (∀ ψ ∈ O, χ (GrothendieckRing.of (A (ordinaryRows C ψ)).rep.1) = m) ∧
      2 * ((O).card : ℤ) * m ^ 2 ≤ (f:ℤ) ^ 2 + f * a ∧
      (2 * ((O).card : ℤ) * m ^ 2 = (f:ℤ) ^ 2 + f * a →
        χ (signClass C) = -1 → χ ≠ pivotalCharacter (P) →
        2 * m * (∑ ψ ∈ O, (dualCodegree ψ)⁻¹) = (1 : ℂ)) := by
  let := SimpleClass.fintype ℂ (Center (D))
  have pos : (0 : ℝ) < f := by
    have h := dualCodegree_positive χ
    rw [hf] at h
    norm_num [Complex.mul_re] at h
    exact_mod_cast h
  obtain ⟨m,mp,h⟩ := perron_integer C χ rational
  obtain ⟨a,ea⟩ := cover_integer C χ rational (GrothendieckRing.of (A χ).rep.1)
  let ψ : ↥(O) ↪ U := (Function.Embedding.subtype _).trans (ordinaryRows C)
  obtain ⟨b,e⟩ := NegativeCentralInvolution.ordinary_line_bound (S) (Z) χ
    (a := (a : ℝ)) (m := (m : ℝ)) pos (by simpa using hf) (by simpa using ea) ψ
    (fun i => ordinary_sign C i.val)
    (fun i => by rw [Complex.ofReal_intCast]; exact h i i.property)
  rw [Fintype.card_coe] at b e
  refine ⟨m,a,mp,ea,h,by exact_mod_cast b,?_⟩
  intro eq neg ne
  have r := e (by exact_mod_cast eq) neg ne
  have deg (i : ↥(O)) : dualCodegree (ψ i) = 2 * dualCodegree i.val :=
    ordinaryCodegree_pullback i.val
  simp only [deg,mul_inv_rev,← Finset.sum_mul,Complex.ofReal_intCast] at r
  rw [show (∑ i : ↥(O), (dualCodegree i.val)⁻¹) = ∑ i ∈ O, (dualCodegree i)⁻¹ from
    Finset.sum_attach (O) (fun i => (dualCodegree i)⁻¹)] at r
  linear_combination r

local notation "K" => (signedGrothendieckRing C →+* ℂ)
local notation "e" => signedDimensionCharacter C

open NegativeCentralInvolution in
/-- Integral signed induction entries of a rational line. Their moments
are controlled independently of the ordinary orbit. -/
theorem signed_orbit_bound [Fintype K]
    (full : Fintype.card K = Fintype.card (SimpleClass C))
    (χ : U) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ)
    {f : ℕ} (hf : dualCodegree χ = 2 * f) :
    ∃ x : K → ℤ,
      (∀ ψ, χ (GrothendieckRing.of (A (negativeRows C ψ)).rep.1) = x ψ) ∧
      (∑ ψ, x ψ) = f ∧ (∑ ψ, x ψ ^ 2) ≤ (f : ℤ) ^ 2 ∧
      x (e) = 1 ∧ ∀ ψ (σ : G), x (σ.toRingHom.comp ψ) = x ψ := by
  let := SimpleClass.fintype ℂ (Center (D))
  have nz : dualCodegree χ ≠ 0 := by
    intro z
    have h := dualCodegree_positive χ
    rw [z,Complex.zero_re] at h
    exact lt_irrefl _ h
  have pos : (0 : ℝ) < f := by
    have h := dualCodegree_positive χ
    rw [hf] at h
    norm_num [Complex.mul_re] at h
    exact_mod_cast h
  choose x hx using fun ψ => cover_integer C χ rational
    (GrothendieckRing.of (A (negativeRows C ψ)).rep.1)
  refine ⟨x,hx,?_,?_,?_,?_⟩
  · have s := signed_induction_sum C full χ
    simp only [hx,hf,mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] at s
    exact_mod_cast s
  · have b := signed_line_bound (S) (Z) χ pos (by simpa using hf)
      (negativeRows C) (negative_sign C) (fun i => (x i : ℝ))
      (fun i => by rw [Complex.ofReal_intCast]; exact hx i)
    exact_mod_cast b
  · have h := line_entry (S) χ (A (pivotalCharacter (P)))
    rw [line_symm (S),pivotal_entry (S),← signedDimensionCharacter_pullback C] at h
    have a := hx (e)
    change χ (GrothendieckRing.of
      (A ((e).comp (quotientMap (signClass C + 1)))).rep.1) = _ at a
    rw [a,← one_div] at h
    exact_mod_cast (div_left_inj' nz).mp h.symm
  intro ψ σ
  suffices (x (σ.toRingHom.comp ψ) : ℂ) = (x ψ : ℂ) from Int.cast_injective this
  rw [← hx,← hx]
  exact rational_entry (S) χ rational (negativeRows C ψ) σ

end CatLib.IntrinsicSphericalization
