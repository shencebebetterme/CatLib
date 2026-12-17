/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:41:48 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BimoduleSupport
public import CatLib.FusionCategory.Grading.DoubleCoset
import CatLib.Models.GradedVec.Twist.DoubleCentralizes

/-! # The double-coset grading of C(G,ω,H,ψ)

Gelaki–Naidu, Theorem 4.1. The grading realizes every allowed output
on each pair of simples. Its construction uses neither a classification
of simple objects nor a choice of projective stabilizer representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open DoubleCosetSupport Frobenius.Hochschild
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H

open GradedVec
open scoped TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- Every free bimodule on a line has a nonzero vector in the generating degree. -/
theorem free_hasDegree (x : G) : HasDegree (hω := hω) (hψ := hψ) (freeBimod (Alg).X (L x)) x := by
  have a : Nontrivial ((Alg).X.obj.obj ⟨1⟩) := (hasDegree_unit (hω := hω) (hψ := hψ) 1).mpr H.one_mem
  have b : Nontrivial (((Alg).X ⊗ L x).obj.obj ⟨x⟩) :=
    (lineRightFiber (Alg).X.obj (one_mul x)).toEquiv.nontrivial_congr.mp a
  obtain ⟨v,hv⟩ := exists_ne (0 : ((Alg).X ⊗ L x).obj.obj ⟨x⟩)
  obtain ⟨w,hw⟩ := exists_ne (0 : (Alg).X.obj.obj ⟨1⟩)
  let V := ((Alg).X ⊗ L x).obj
  refine ⟨pureTensor V (Alg).X.obj (mul_one x) v w, 0, fun eq => ?_⟩
  exact tmul_ne_zero_of_ne_zero k hv hw (convolutionι_injective V (Alg).X.obj (mul_one x)
    (eq.trans (map_zero _).symm))

variable [IsAlgClosed k] [CharZero k]

/-- Evaluation on a free bimodule detects degrees on simple summands. -/
theorem HasDegree.constituent {P : GroupTheoreticalCategory hω H ψ hψ} {x : G}
    (a : HasDegree P x) :
    ∃ i : SimpleClass D, HasDegree i.rep x ∧ ∃ f : i.rep ⟶ P, f ≠ 0 := by
  let U : D := freeBimod (Alg).X (L x)
  let : Nontrivial (U ⟶ P) := (hasDegree_iff_hom P x).mp a
  obtain ⟨f,nz⟩ := exists_ne (0 : U ⟶ P)
  obtain ⟨n,v,⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := k) P).exists_rep_decomposition
  let V (i : Fin n) := (v i).rep
  have t : ∃ i, f ≫ e.hom ≫ biproduct.π V i ≠ 0 := by
    by_contra! h
    apply nz
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro i
    simpa only [Category.assoc,zero_comp] using h i
  obtain ⟨i,hi⟩ := t
  refine ⟨v i, (hasDegree_iff_hom _ _).mpr (show Nontrivial (U ⟶ (v i).rep) from ⟨⟨_,0,hi⟩⟩), biproduct.ι V i ≫ e.inv, ?_⟩
  intro h
  apply id_nonzero (v i).rep
  calc
    _ = (biproduct.ι V i ≫ e.inv) ≫ e.hom ≫ biproduct.π V i := by simp [V]
    _ = 0 := by rw [h,zero_comp]

/-- The unique double coset supporting the underlying graded vector space. -/
def degree (i : SimpleClass D) : Label H := q (exists_degree i.rep).choose

theorem degree_iff (i : SimpleClass D) (x : G) :
    degree i = q x ↔ HasDegree i.rep x :=
  ⟨(exists_degree i.rep).choose_spec.transport, (exists_degree i.rep).choose_spec.unique⟩

theorem degree_surjective : Function.Surjective (degree (hω := hω) (hψ := hψ)) := by
  intro a
  obtain ⟨i,h,_⟩ := (free_hasDegree (hω := hω) (hψ := hψ) a.out).constituent
  exact ⟨i,((degree_iff i _).mpr h).trans (DoubleCoset.out_eq' a)⟩

theorem degree_unit : degree (fusionUnitClass (C := D) k) = q 1 :=
  (degree_iff _ _).mpr (((hasDegree_unit (hω := hω) (hψ := hψ) 1).mpr H.one_mem).of_retract
    (.ofIso (fusionUnitClassRepIso k).symm))

variable [Fintype (SimpleClass (GroupTheoreticalCategory hω H ψ hψ))]
local notation "B" => fusionBasedRingData (C := D) k

theorem degree_mul {i j l : SimpleClass D} (nz : (B).coeff i j l ≠ 0) :
    Occurs H (degree i) (degree j) (degree l) := by
  obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k i j l).mp nz
  obtain ⟨g,e⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract hf
  obtain ⟨z,hz⟩ := exists_degree l.rep
  obtain ⟨x,y,hx,hy,rfl⟩ := hasDegree_tensor_iff.mp (hz.of_retract
    (show Retract l.rep (i.rep ⊗ j.rep) from ⟨f,g,e⟩))
  exact ⟨x,y,((degree_iff i x).mpr hx).symm, ((degree_iff j y).mpr hy).symm,
    ((degree_iff l _).mpr hz).symm⟩

/-- The intrinsic double-coset grading on the fusion rules of C(G,ω,H,ψ). -/
def grading : DoubleCosetGrading (B) H where
  degree := degree
  unit {i} h := by
    change (fusionClassBasis k).repr 1 i ≠ 0 at h
    rw [← fusionClassBasis_unit k, Module.Basis.repr_self, Finsupp.single_apply] at h
    obtain rfl : fusionUnitClass k = i := by split at h <;> simp_all
    exact degree_unit
  dual {i} {g} e := by
    have hu : (B).basis (fusionUnitClass k) = 1 := fusionClassBasis_unit k
    obtain ⟨x,y,hx,hy,hxy⟩ := degree_mul (((B).coeff_dual_unit hu i).trans_ne one_ne_zero)
    have h : x*y ∈ H := unit_iff.mp (hxy.trans degree_unit)
    have t : q x⁻¹ = q y := DoubleCoset.eq.mpr ⟨1,H.one_mem,x*y,h,by group⟩
    exact hy.symm.trans (t.symm.trans (DoubleCosetGrading.inv_degree H (hx.trans e)))
  mul := degree_mul

/-- The strong hypothesis needed to project the full adjoint series. -/
theorem grading_fullProducts : (grading (hω := hω) (hψ := hψ)).FullProducts where
  surj := degree_surjective
  lift {i j x y} e f := by
    obtain ⟨l,h,t⟩ := (((degree_iff i x).mp e).mul ((degree_iff j y).mp f)).constituent
    exact ⟨l,(degree_iff _ _).mpr h,(fusion_coeff_ne_zero_iff k _ _ _).mpr t⟩

theorem grading_faithful : (grading (hω := hω) (hψ := hψ)).Faithful :=
  grading_fullProducts.faithful

/-- The neutral simples are exactly those supported on H. -/
theorem neutral_iff (i : SimpleClass D) :
    (grading (hω := hω) (hψ := hψ)).neutral i.rep ↔ ∀ x, HasDegree i.rep x → x ∈ H := by
  rw [DoubleCosetGrading.neutral, simpleSupport.rep_iff]
  change degree i = q 1 ↔ _
  refine ⟨fun a x b => unit_iff.mp (((degree_iff i x).mpr b).symm.trans a),fun h => ?_⟩
  obtain ⟨x,hx⟩ := exists_degree i.rep
  exact ((degree_iff i x).mpr hx).trans (unit_iff.mpr (h x hx))

/-- The nilpotence criterion expressed using the actual neutral bimodules. -/
theorem nilpotent_iff :
    IsNilpotentFusion D ↔ H.IsSubnormal ∧
      ∃ m : ℕ, ∀ X : D, adjointSubcategory^[m] (grading (hω := hω) (hψ := hψ)).neutral X → IsSumOfTensorUnits X :=
  grading_fullProducts.fusion_nilpotent_iff

end CatLib.GroupTheoreticalCategory
