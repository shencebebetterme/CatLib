/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:35:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SquareChannel
public import CatLib.NumberTheory.ComplexEmbeddings

/-! # Twists visible through the tensor square

The Galois action on the modular columns transports the second indicator
and its conjugate with opposite phases. Rotation identifies the quotient
of these phases with the discrepancy between the first and second Galois
actions on the source twist. An odd multiplicity prevents cancellation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)
local notation "rib" => ribbonCenterOfSpherical ℂ p hs
local notation "t" => twistScalar ℂ (rib)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)
local notation "S" => centerNormalizedS p (rib)
local notation "q" => generalizedIndicator p (rib) (centerBraidingTwist_induced p)

theorem channel_twist_move (x : I) (σ : ℂ ≃+* ℂ) {u : ℂ}
    (scale : ∀ z ∈ spectrum p hs x, σ (z^2) = u * z^2)
    (b : J) (odd : ¬ Even (Module.finrank ℂ (b.rep.1 ⟶ x.rep ⊗ x.rep))) :
    σ (σ (t b)) = σ (t b) * u^2 := by
  obtain ⟨π,ε,sign,col,move⟩ := centerHopf_galois_permutation p hs (rib)
    (centerBraidingTwist_induced p) σ
  have gal := centerSquaredTwistSymmetry p hs (rib) (centerBraidingTwist_induced p) σ b (π b) (move b)
  let f (j : J) := Module.finrank ℂ (j.rep.1 ⟶ x.rep)
  have shift (j : J) (hj : f j ≠ 0) : σ ((t j)^2) = u * (t j)^2 := by
    have nz : B x j ≠ 0 := by
      unfold f at hj
      rw [← simple_hom_finrank_swap ℂ x.rep j.rep.1] at hj
      exact hj
    exact scale _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,nz⟩,rfl⟩)
  have dual (i j : J) : conj (S j i) = S (fusionDualClass ℂ j) i := by
    change conj ((rib).sMatrix ℂ j i / D) = (rib).sMatrix ℂ (fusionDualClass ℂ j) i / D
    rw [sMatrix_dual_left,map_div₀]
    simp only [map_sum,map_pow,sphericalDimension_real p hs]
  have tr (i : J) : q i x.rep 1 1 =
      ∑ j : J, conj (S j i) * ((t j)^2 * (f j : ℂ)) := by
    rw [centerWindingOneFormula p hs (rib) (centerBraidingTwist_induced p)]
    rfl
  have back (i : J) : conj (q i x.rep 1 1) =
      ∑ j : J, S j i * (((t j)^2)⁻¹ * (f j : ℂ)) := by
    rw [tr]
    simp only [map_sum,map_mul,Complex.conj_conj,map_pow,map_natCast,inv_pow,
      ← Complex.inv_eq_conj (ribbonTwist_norm_one (rib) _)]
  have a : σ (q b x.rep 1 1) = ε b * u * q (π b) x.rep 1 1 := by
    rw [tr,tr,map_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : f j = 0
    · simp [hj]
    rw [dual,dual,map_mul,map_mul,shift j hj,col,map_natCast]
    ring
  have c : σ (conj (q b x.rep 1 1)) = ε b * u⁻¹ * conj (q (π b) x.rep 1 1) := by
    rw [back,back,map_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : f j = 0
    · simp [hj]
    rw [map_mul,map_mul,map_inv₀,shift j hj,col,map_natCast,mul_inv]
    ring
  have live : q b x.rep 1 1 ≠ 0 := fun h => odd ((second_phase p hs x b).2 h)
  have nz := a.symm.trans_ne ((map_ne_zero_iff σ σ.injective).mpr live)
  have e := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have v := right_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have w := right_ne_zero_of_mul nz
  rw [(second_phase p hs x b).1,(second_phase p hs x (π b)).1,map_mul,a,← gal] at c
  field_simp at c
  exact c.symm

omit [Fintype I] [Fintype J] in
theorem vacuum_odd (x : I) (sd : x.rep ≅ x.repᘁ) :
    ¬ Even (Module.finrank ℂ ((fusionUnitClass (C := Center C) ℂ).rep.1 ⟶ x.rep ⊗ x.rep)) := by
  have unit : (fusionUnitClass (C := Center C) ℂ).rep.1 ≅ 𝟙_ C :=
    (Center.forget C).mapIso (fusionUnitClassRepIso ℂ)
  rw [(Linear.homCongr ℂ unit (sd ⊗ᵢ sd)).finrank_eq,(dualSquareForms ℂ x.rep).finrank_eq,
    (Linear.homCongr ℂ (Iso.refl x.rep) sd.symm).finrank_eq,finrank_endomorphism_simple_eq_one]
  simp

private theorem root_mem_of_fixed (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] {z : ℂ} (torsion : IsOfFinOrder z)
    (fixed : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x = x) → σ z = z) : z ∈ K := by
  let A := algebraicClosure ℚ ℂ
  have sub : K ≤ A := fun x hx => mem_algebraicClosure_iff'.mpr
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x,hx⟩ : K)).map K.val)
  let E := IntermediateField.restrict sub
  obtain ⟨n,hn,root⟩ := torsion.exists_pow_eq_one
  have int : IsIntegral ℚ z := IsIntegral.of_pow hn (by rw [root]; exact isIntegral_one)
  let w : A := ⟨z,mem_algebraicClosure_iff'.mpr int⟩
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have inside : w ∈ Set.range (algebraMap E A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed w).mpr
    intro f
    obtain ⟨σ,hσ⟩ := extend_algebraicNumbers_aut f.toRingEquiv
    have fix (x : ℂ) (hx : x ∈ K) : σ x = x := by
      let y : A := ⟨x,sub hx⟩
      let v : E := ⟨y,(IntermediateField.mem_restrict sub y).mpr hx⟩
      exact (hσ y).trans (congrArg Subtype.val (f.commutes v))
    exact Subtype.val_injective ((hσ w).symm.trans (fixed σ fix))
  obtain ⟨v,hv⟩ := inside
  have e : (v.val.val : ℂ) = z := congrArg Subtype.val hv
  rw [← e]
  exact (IntermediateField.mem_restrict sub v.val).mp v.property

theorem channel_twist_field (x : I) (sd : x.rep ≅ x.repᘁ)
    (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K]
    (ratios : ∀ z ∈ spectrum p hs x, ∀ w ∈ spectrum p hs x, z^2 / w^2 ∈ K)
    (b : J) (odd : ¬ Even (Module.finrank ℂ (b.rep.1 ⟶ x.rep ⊗ x.rep))) :
    t b ∈ K := by
  apply root_mem_of_fixed K (twistScalar_isOfFinOrder ℂ (rib) b (Vafa.simpleTwist_isOfFinOrder ℂ _ b))
  intro σ fix
  have scale : ∃ u : ℂ, ∀ z ∈ spectrum p hs x, σ (z^2) = u * z^2 := by
    by_cases h : (spectrum p hs x).Nonempty
    · obtain ⟨w,hw⟩ := h
      have nw : w ≠ 0 := by
        obtain ⟨j,_,rfl⟩ := mem_image.mp hw
        exact centerTwistScalar_ne_zero (rib) _
      refine ⟨σ (w^2) / w^2,fun z hz => ?_⟩
      have e := fix _ (ratios z hz w hw)
      rw [map_div₀] at e
      have n := pow_ne_zero 2 nw
      have m := (map_ne_zero_iff σ σ.injective).mpr n
      field_simp at e ⊢
      exact e
    exact ⟨1,fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨u,hu⟩ := scale
  have one := channel_twist_move p hs x σ hu (fusionUnitClass ℂ) (vacuum_odd x sd)
  have vac : t (fusionUnitClass ℂ) = 1 := by
    let v := fusionUnitClass (C := Center C) ℂ
    exact twistScalar_eq_one_of_occurs ℂ (rib) (𝟙_ (Center C)) (twist_tensorUnit (rib).toBraidingTwist) v (by
      rw [(Linear.homCongr ℂ (Iso.refl v.rep) (fusionUnitClassRepIso (C := Center C) ℂ).symm).finrank_eq,
        finrank_endomorphism_simple_eq_one]
      decide)
  rw [vac,map_one,map_one,one_mul] at one
  have e := channel_twist_move p hs x σ hu b odd
  rw [← one,mul_one] at e
  exact σ.injective e

end CatLib.Frobenius.Tower
