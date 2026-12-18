/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:45:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubcategoryRows
public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Center.DualMultiplicity
public import CatLib.FusionCategory.Dimension.DualComparisonTrace
public import CatLib.FusionCategory.IsotypicBasis
public import CatLib.FusionCategory.SubcategoryProjector

/-! # Partial trace of the subcategory projector

Closing the last strand of the support projector gives a natural endomorphism
of the identity which commutes with the subcategory action. Its scalar is
constant on each orbit, even for nonpositive pivotal dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

open Semisimple
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace OrbitProjector
variable (p : PivotalStructure C) (S : ClosedSimpleClasses ℂ C)
local notation "P" => simpleSupportProjector ℂ S.mem
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
local notation "O" => orbit (B) (S.mem : Set I)

theorem multiplicity (x i a : I) :
    Module.finrank ℂ (a.rep ⟶ i.rep ⊗ (x.repᘁ : C)) =
      fusionMultiplicity ℂ a.rep x.rep i.rep :=
  (tensorRightHomLinearEquiv ℂ a.rep x.rep (x.repᘁ : C) i.rep).finrank_eq.symm.trans
    (hom_finrank_symmetric ℂ _ _)

theorem reciprocity (x i a : I) :
    fusionMultiplicity ℂ i.rep (fusionDualClass ℂ x).rep a.rep =
      fusionMultiplicity ℂ a.rep x.rep i.rep := by
  let := simple_rightDual ℂ x.rep
  exact (fusionMultiplicity_congr ℂ (Iso.refl i.rep) (SimpleClass.repOfIso (x.repᘁ : C))
    (Iso.refl a.rep)).trans (multiplicity x i a)

theorem trace (Z : C) :
    comparisonTrace ℂ p.iso Z ((P).app Z) =
      ∑ a ∈ univ.filter S.mem, (Module.finrank ℂ (a.rep ⟶ Z) : ℂ) * δ a := by
  let t (X : C) : (X ⟶ X) →ₗ[ℂ] ℂ := (comparisonTrace ℂ p.iso X).comp (Linear.rightComp ℂ X ((P).app X))
  have cyc {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : t X (f ≫ g) = t Y (g ≫ f) := by
    change comparisonTrace ℂ p.iso X ((f ≫ g) ≫ (P).app X) =
      comparisonTrace ℂ p.iso Y ((g ≫ f) ≫ (P).app Y)
    have nat : f ≫ (P).app Y = (P).app X ≫ f := (P).naturality f
    rw [Category.assoc, comparisonTrace_cyclic, Category.assoc, Category.assoc, nat]
  have val (a : I) : t a.rep (𝟙 _) = if S.mem a then δ a else 0 := by
    change comparisonTrace ℂ p.iso a.rep (𝟙 _ ≫ (P).app a.rep) = _
    rw [Category.id_comp, simpleSupportProjector_rep]
    split
    · change quantumDimension ℂ (𝟙 _ ≫ p.iso.hom.app a.rep) = _
      rw [Category.id_comp]
      rfl
    · exact map_zero _
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition ℂ Z
  have h := cyclicTrace_decomposition ℂ t (fun a b => cyc a b) e
  have eq : t Z (𝟙 _) = comparisonTrace ℂ p.iso Z ((P).app Z) := by
    change comparisonTrace ℂ p.iso Z (𝟙 _ ≫ (P).app Z) = _
    rw [Category.id_comp]
  rw [← eq,h,sum_filter]
  have w := sum_simple_weights ℂ e (fun i => if S.mem i then δ i else 0)
  simp only [SimpleClass.of_rep, mul_ite, mul_zero] at w
  simpa only [val] using w

def close (V Z : C) : Z ⟶ Z := pivotalPartialRight p ((P).app (Z ⊗ V))

theorem scalar (x : I) (V : C) :
    ∃ c : ℂ, ∀ i ∈ O x, close p S V i.rep = c • 𝟙 i.rep := by
  let c := simpleScalar ℂ x.rep (close p S V x.rep)
  have hx : close p S V x.rep = c • 𝟙 x.rep := (simpleScalar_smul_id ℂ _).symm
  refine ⟨c, ?_⟩
  rintro i ⟨a,ha,occ⟩
  obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff ℂ a x i).mp occ
  let := mono_of_nonzero_from_simple hf
  have eq : close p S V (a.rep ⊗ x.rep) = c • 𝟙 _ := by
    let e := α_ a.rep x.rep V
    have move : (P).app ((a.rep ⊗ x.rep) ⊗ V) =
        e.hom ≫ (P).app (a.rep ⊗ (x.rep ⊗ V)) ≫ e.inv := by
      rw [← Category.assoc]
      have nat : e.hom ≫ (P).app _ = (P).app _ ≫ e.hom := (P).naturality e.hom
      rw [nat,Category.assoc,e.hom_inv_id]
      exact (Category.comp_id _).symm
    unfold close at hx ⊢
    rw [move,S.supportProjector_tensor_left ((S.simple_rep a).mpr ha),
      pivotalPartialRight_whiskerLeft,hx,MonoidalLinear.whiskerLeft_smul,whiskerLeft_id]
  have slide : f ≫ close p S V (a.rep ⊗ x.rep) = close p S V i.rep ≫ f :=
    pivotalPartialRight_naturality p V f _ _ ((P).naturality (f ▷ V))
  apply (cancel_mono f).mp
  rw [← slide,eq,Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp]

def entry (x i : I) : ℂ :=
  ∑ a ∈ univ.filter S.mem, (fusionMultiplicity ℂ a.rep x.rep i.rep : ℂ) * δ a

theorem proportional (x : I) : ∃ c : ℂ, ∀ i ∈ O x, entry p S x i = c * δ i := by
  obtain ⟨c,h⟩ := scalar p S x (x.repᘁ : C)
  refine ⟨c,fun i hi => ?_⟩
  have tr : comparisonTrace ℂ p.iso (i.rep ⊗ (x.repᘁ : C)) ((P).app (i.rep ⊗ (x.repᘁ : C))) =
      comparisonTrace ℂ p.iso i.rep (close p S (x.repᘁ : C) i.rep) :=
    congrArg (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm (trace_partial_right p _)
  rw [trace,h i hi,map_smul] at tr
  simp_rw [multiplicity] at tr
  have id : comparisonTrace ℂ p.iso i.rep (𝟙 _) = δ i := by
    change quantumDimension ℂ (𝟙 _ ≫ p.iso.hom.app i.rep) = _
    rw [Category.id_comp]
    rfl
  rw [id] at tr
  exact tr

private theorem row (a x : I) :
    ∑ i : I, (fusionMultiplicity ℂ a.rep x.rep i.rep : ℂ) * δ i = δ a * δ x :=
  (pivotalDimension_sum_simples ℂ p (a.rep ⊗ x.rep)).symm.trans
    (pivotalDimension_tensor ℂ p a.rep x.rep)

/-- The internal endomorphism dimension times the orbit mass. -/
theorem partial_mass (x : I) :
    entry p S x x * (∑ i ∈ univ.filter (· ∈ O x), δ i ^ 2) =
      (∑ a ∈ univ.filter S.mem, δ a ^ 2) * δ x ^ 2 := by
  obtain ⟨c,prop⟩ := proportional p S x
  have eq : c * (∑ i ∈ univ.filter (· ∈ O x), δ i ^ 2) =
      (∑ a ∈ univ.filter S.mem, δ a ^ 2) * δ x := by
    calc
      _ = ∑ i ∈ univ.filter (· ∈ O x), entry p S x i * δ i := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by rw [prop i (mem_filter.mp hi).2,sq,mul_assoc]
      _ = ∑ i, entry p S x i * δ i := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        suffices z : entry p S x i = 0 by rw [z,zero_mul]
        apply sum_eq_zero
        intro a ha
        have z : fusionMultiplicity ℂ a.rep x.rep i.rep = 0 := by
          by_contra nz
          exact hi (mem_filter.mpr ⟨mem_univ _,⟨a,(mem_filter.mp ha).2,
            (Perron.occurs _ _ _).mpr (Nat.cast_ne_zero.mpr nz)⟩⟩)
        rw [z,Nat.cast_zero,zero_mul]
      _ = _ := by
        simp only [entry,sum_mul,mul_assoc]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        simp_rw [mul_left_comm _ (δ a)]
        rw [← mul_sum,row,sq,mul_assoc]
  rw [prop x (self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_labels S) x),
    mul_right_comm,eq,sq,mul_assoc]

theorem diagonal_mass_ne (hs : p.IsSpherical) (x : I) :
    entry p S x x * (∑ i ∈ univ.filter (· ∈ O x), δ i ^ 2) ≠ 0 := by
  let := SimpleClass.fintype ℂ S.Category
  let s := simpleDoubleDualIso (C := C) ℂ
  have nz : (∑ a ∈ univ.filter S.mem, δ a ^ 2) ≠ 0 := by
    have eq : (∑ a ∈ univ.filter S.mem, δ a ^ 2) = S.categoricalDim := by
      rw [S.categoricalDim_eq_sum s]
      simp_rw [pivotal_square p hs,norm_eq C s]
      exact sum_subtype _ (by simp : ∀ i, i ∈ univ.filter S.mem ↔ S.mem i) (fun i => d i ^ 2)
    rw [eq,S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
    exact categoricalDimOfIso_ne_zero (C := S.Category) ℂ (simpleDoubleDualIso ℂ)
  have nd : δ x ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)
  exact (partial_mass p S x).trans_ne (mul_ne_zero nz (pow_ne_zero 2 nd))

/-- The orbit has precisely one copy of the pivotal character of the
subcategory. The formula also covers an orbit outside the subcategory. -/
theorem orbit_trace (hs : p.IsSpherical) (x : I) :
    ∑ i ∈ univ.filter (· ∈ O x), entry p S i i = ∑ a ∈ univ.filter S.mem, δ a ^ 2 := by
  have ne := right_ne_zero_of_mul (diagonal_mass_ne p S hs x)
  apply mul_right_cancel₀ ne
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := partial_mass p S i
  have same : O i = O x := orbit_eq (B) (closed_labels S) (mem_filter.mp hi).2
  rwa [same] at h

end OrbitProjector
end CatLib.Frobenius.Tower
