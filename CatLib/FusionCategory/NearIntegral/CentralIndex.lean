/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:11:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferRestriction.Index
public import CatLib.FusionCategory.NearIntegral.Spectrum.Lifts
public import CatLib.FusionCategory.Center.MultiplicityFree

/-! # Central subrings in irrational near-integral categories -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)



open InducedUnit.TransferRestriction
local notation "U" => centralInductionObj ℂ (𝟙_ C)
variable (S : ClosedSimpleClasses ℂ C)
local notation "P" => (∑ i ∈ univ.filter S.mem, n i^2 : ℤ)

include h
omit [Fintype (SimpleClass (Center C))] in
theorem positive_embedding (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ Y : C, ∃ a : ℝ, 0 ≤ a ∧ σ (pivotalDimension ℂ p Y) = a := by
  obtain ⟨σ,_,e⟩ := h.swap_roots p irr
  obtain ⟨τ,q⟩ : ∃ τ : ℂ ≃ₐ[ℚ] ℂ, τ x = (fusionFPDim ℂ ρ.rep : ℂ) := by
    rcases h.pivotal_root p with f|f
    · exact ⟨AlgEquiv.refl,rfl.trans f⟩
    · exact ⟨σ,by dsimp only at f; linear_combination e-f⟩
  refine ⟨τ,fun Y => ⟨∑ i : I, (Module.finrank ℂ (i.rep ⟶ Y) : ℝ) * fusionFPDim ℂ i.rep,
    sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos ℂ i).le),?_⟩⟩
  rw [pivotalDimension_sum_simples,map_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_natCast,Complex.ofReal_mul,Complex.ofReal_natCast]
  by_cases a : i = ρ
  · rw [a,q]
  simp only [h.pivotal_dimension p a,h.fusion_natural a,Complex.ofReal_natCast,map_natCast]

omit [Fintype (SimpleClass (Center C))] in
theorem submass (off : ¬ S.mem ρ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ (∑ i ∈ univ.filter S.mem, pivotalDimension ℂ p i.rep^2) = (P : ℂ) := by
  rw [map_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  have e : i ≠ ρ := by rintro rfl; exact off (mem_filter.mp hi).2
  simp only [h.pivotal_dimension p e,h.fusion_natural e,Complex.ofReal_natCast,map_pow,map_natCast,
    Int.cast_pow,Int.cast_natCast]

/-- If the vacuum multiplicity of a summand of central induction is v > 1,
the ordinary dimension is at least v² times the dimension of any central
based subring of the complement. -/
theorem central_index (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (off : ¬ S.mem ρ) (hc : Central S) (b : L) (v : 1 < vacuum b) :
    (vacuum b : ℤ)^2 * P ≤ N := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨σ,pos⟩ := h.positive_embedding p irr
  obtain ⟨s,r,pair⟩ := orthogonal_summands b U
  let J := Fin (Module.finrank ℂ (b.rep ⟶ U))
  let o : J := ⟨0,by rw [vacuum_induction]; omega⟩
  have sr := diagonal s r pair o
  have comm := h.cut_comm p hs (r o ≫ s o) (by rw [Category.assoc,h.repeated_zero p hs irr b v,comp_zero])
  let V := 𝟙 b.rep.1 - piece ρ (s o) (r o)
  have vv : V ≫ V = V := by
    simp only [V,Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
      piece_idem (s o) (r o) sr comm,sub_self,sub_zero]
  have support : V ≫ (∑ j : J, (s j).f ≫ mask S ≫ (r j).f) =
      ∑ j : J, (s j).f ≫ mask S ≫ (r j).f := by
    rw [Preadditive.comp_sum]
    apply sum_congr rfl
    intro j _
    have kill : cut ρ ≫ mask S = 0 := by
      rw [cut,Category.assoc,inc S ρ,ite_eq_right off,comp_zero]
    rw [Preadditive.sub_comp,Category.id_comp,← Category.assoc (piece ρ (s o) (r o)),
      h.piece_basis p hs (s o) (r o) sr _ (h.repeated_zero p hs irr b v _),
      Category.assoc,← Category.assoc (cut ρ),kill,zero_comp,comp_zero,sub_zero]
  have dim : pivotalScalarTrace ℂ p b.rep.1 V * (∑ i : I, pivotalDimension ℂ p i.rep ^ 2) = N * pivotalDimension ℂ p b.rep.1 := by
    have tid : pivotalScalarTrace ℂ p b.rep.1 (𝟙 _) = pivotalDimension ℂ p b.rep.1 := by
      change quantumDimension ℂ (𝟙 _ ≫ _) = _
      rw [Category.id_comp]
      rfl
    unfold V
    rw [map_sub,tid,sub_mul,piece_trace p hs (s o) (r o) sr,h.pivotal_global]
    ring
  have nz : pivotalDimension ℂ p b.rep.1 ≠ 0 := by
    let R := ribbonCenterOfSpherical ℂ p hs
    have e := ribbonSimpleDimension_ne_zero R b
    rwa [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p R
      (centerBraidingTwist_induced p)] at e
  have le := TransferRestriction.index s r pair o hc hs σ pos V vv support dim nz
  rw [h.submass p S off σ,Fintype.card_fin,vacuum_induction] at le
  exact_mod_cast le

theorem lifted_subring (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) :
    ∃ A : ClosedSimpleClasses ℂ C, Central A ∧ ¬ A.mem ρ ∧
      ∀ i : I, i ≠ ρ → (∃ Z : Center C, Nonempty (i.rep ≅ Z.1)) → A.mem i := by
  let R (i : I) := i ≠ ρ ∧ ∃ Z : Center C, Nonempty (i.rep ≅ Z.1)
  let h' := h
  obtain ⟨A,t⟩ := h'
  have one : R (fusionUnitClass ℂ) :=
    ⟨(t _).mp A.unit,𝟙_ (Center C),⟨fusionUnitClassRepIso ℂ⟩⟩
  have prod (i j l : I) (hi : R i) (hj : R j) (nzl : fusionMultiplicity ℂ i.rep j.rep l.rep ≠ 0) :
      R l := by
    obtain ⟨ei,X,⟨xiso⟩⟩ := hi
    obtain ⟨ej,Y,⟨yiso⟩⟩ := hj
    have a := (t i).mpr ei
    have b := (t j).mpr ej
    refine ⟨(t l).mp (A.mul _ _ _ a b nzl),?_⟩
    let Z := X ⊗ Y
    let e : i.rep ⊗ j.rep ≅ (Center.forget C).obj Z := tensorIso xiso yiso
    have w := Nat.pos_of_ne_zero nzl
    unfold fusionMultiplicity at w
    rw [(Linear.homCongr ℂ (Iso.refl _) e).finrank_eq,hom_finrank_image ℂ (Center.forget C)] at w
    obtain ⟨k,_,wk⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp w
    obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right wk)
    obtain ⟨g,ng⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_left wk)
    have hk : coeff k ρ = 0 := by
      let := mono_of_nonzero_from_simple nf
      have ha := A.isTensor.of_mono ((Center.forget C).map f)
        (A.isTensor.of_iso e (A.isTensor.tensor ((A.simple_rep i).mpr a) ((A.simple_rep j).mpr b)))
      by_contra nz
      change A.property k.rep.1 at ha
      exact (t ρ).mp (ha ρ (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz))) rfl
    let := (IsMultifusionCategory.semisimple (k:=ℂ) k.rep.1).simple_of_end_finrank_one ℂ
      (by simpa only [eq_self,ite_true] using Spectrum.ordinary_hom h irr k k hk hk)
    change l.rep ⟶ k.rep.1 at g
    let := isIso_of_hom_simple ng
    exact ⟨k.rep,⟨asIso g⟩⟩
  refine ⟨ClosedSimpleClasses.ofTensorClosed ℂ R one prod,?_,fun u => u.1 rfl,fun i a b => ⟨a,b⟩⟩
  rintro i ⟨_,Z,⟨e⟩⟩ j l
  let iso := whiskerRightIso e j.rep ≪≫ Z.2.β j.rep ≪≫ whiskerLeftIso j.rep e.symm
  exact (Linear.homCongr ℂ (Iso.refl l.rep) iso).finrank_eq

open Spectrum

/-- The ordinary central lifts have positive total squared dimension.
A repeated constituent bounds this sum by the index estimate. -/
theorem lifted_index (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (b : L) (v : 1 < vacuum b) :
    (vacuum b : ℤ)^2 * (∑ i : L, Column.weight ρ i) ≤ N ∧
      0 < ∑ i : L, Column.weight ρ i := by
  obtain ⟨A,hc,off,lift⟩ := h.lifted_subring irr
  obtain ⟨T,t,sub,e,cov⟩ := ordinary_support h irr
  have incl : T ⊆ univ.filter A.mem := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lift i (mem_erase.mp (sub hi)).1 (cov i hi)⟩
  let l := ∑ i ∈ T, n i ^ 2
  have upper : (vacuum b : ℤ)^2 * l ≤ N := by
    apply le_trans _ (h.central_index A irr off hc b v)
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg incl
      (fun i _ _ => sq_nonneg _)) (sq_nonneg _)
  have lp : 0 < l := by
    apply sum_pos _ t
    intro i hi
    apply sq_pos_of_pos
    have q := fusionFPDim_rep_pos ℂ i
    rw [h.fusion_natural (mem_erase.mp (sub hi)).1] at q
    dsimp only
    exact_mod_cast q
  rw [e]
  exact ⟨upper,lp⟩

theorem vacuum_sq_le_gcd (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (a : ℤ) (dvd : N ∣ a * ∑ i : L, Column.weight ρ i) (b : L) (v : 1 < vacuum b) :
    vacuum b ^ 2 ≤ Int.gcd N a := by
  let l := ∑ i : L, Column.weight ρ i
  obtain ⟨upper,lp⟩ := h.lifted_index irr b v
  have div : N ∣ (Int.gcd N a : ℤ)*l := by
    rw [Int.gcd_eq_gcd_ab,add_mul,mul_assoc,mul_right_comm a]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left dvd _)
  have np := h.mass_positive
  have gp : (0 : ℤ) < Int.gcd N a := by
    have ne : Int.gcd N a ≠ 0 := by
      intro z
      have g := Int.gcd_dvd_left N a
      rw [z,Nat.cast_zero,zero_dvd_iff] at g
      exact np.ne' g
    positivity
  exact_mod_cast le_of_mul_le_mul_right (upper.trans (Int.le_of_dvd (mul_pos gp lp) div)) lp

theorem commutative_of_small_gcd (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (a : ℤ) (dvd : N ∣ a * ∑ i : L, Column.weight ρ i)
    (small : Int.gcd N a < 4) : IsMulCommutative (GrothendieckRing C) := by
  obtain ⟨p,_⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  apply (commutative_iff_multiplicity_free p).mpr
  intro b
  rw [vacuum_induction]
  by_contra! v
  have w := h.vacuum_sq_le_gcd irr a dvd b v
  exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_left (show 2 ≤ vacuum b from v) 2) w)) small

end CatLib.IsNearIntegralAt
