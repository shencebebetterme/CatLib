/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:53:55 +08:00
-/
module

public import CatLib.FusionCategory.Center.CondensationTwists
public import CatLib.FusionCategory.Symmetric.Separability

/-! # Branching of ribbon modular data under condensation

Kirillov–Ostrik, Theorem 4.1. Neither pseudo-unitarity nor positivity
of the chosen spherical structure is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (LocalModules A))]
    (nd : IsMugerNondegenerate C)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass (LocalModules A)
local notation "B" => branchMatrix A
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "a" => pivotalDimension ℂ r.toBraidingTwist.toPivotal A
local notation "S" => r.sMatrix ℂ
local notation "b" => ribbon ℂ A h r ht

omit [Fintype I] [Fintype J] in
include ht in
/-- Kirillov–Ostrik Definition 1.11 implies separability. Only perfection
of the multiplication pairing is used, so no normalization of ε is needed. -/
theorem etale_of_rigid [IsCommMonObj A] (hc : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    (ε : A ⟶ 𝟙_ C) [IsIso (FrobeniusPairing.toDual ε)] (nz : (a) ≠ 0) :
    IsConnectedEtaleAlgebraObject ℂ A := by
  refine ⟨⟨inferInstance, FrobeniusPairing.separable_of_connected_pairing ℂ A hc ε ?_⟩,hc⟩
  intro z
  apply nz
  change quantumDimension ℂ (r.θ.hom.app A ≫ (drinfeldIso A).hom) = 0
  erw [ht, Category.id_comp]
  have e : leftQuantumTrace (drinfeldIso A).hom = 0 := End.ext z
  unfold quantumDimension
  rw [e,map_zero]

omit [Fintype I] in
/-- The unit row computes the dimensions of the local simples. -/
theorem branch_vacuum (j : J) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    (B * (b).sMatrix ℂ) u j = ribbonSimpleDimension (b) j := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  rw [Matrix.mul_apply]
  simp only [branch_unit A h,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact sMatrix_vacuum_over ℂ _ _

include nd in
/-- The vacuum entry determines the normalization. The same argument
shows that every conjugate of the algebra dimension is positive. -/
theorem branch_normalization :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    (∀ σ : ℂ ≃+* ℂ, ∃ x : ℝ, 0 < x ∧ σ (a) = (x : ℂ)) ∧
      S * B = (a) • (B * (b).sMatrix ℂ) := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  obtain ⟨d,pos,eq⟩ := branch_equation (Witt.ofCategory ℂ C nd) A h r ht
  let D := ∑ i : I, ribbonSimpleDimension r i ^ 2
  let v : J := fusionUnitClass ℂ
  change D • (B * (b).sMatrix ℂ) = d • (S * B) at eq
  have ratio : D = d * (a) := by
    have e := congrArg (fun M : Matrix I J ℂ => M (u) v) eq
    dsimp only [Matrix.smul_apply,smul_eq_mul] at e
    rw [branch_vacuum,branch_dimension] at e
    change D * ribbonSimpleDimensionOver ℂ (b) (fusionUnitClass ℂ) = _ at e
    rwa [ribbonDimension_vacuum_over,mul_one] at e
  constructor
  · intro σ
    obtain ⟨x,hx,ex⟩ := pos σ
    obtain ⟨y,hy,ey⟩ := conjugate_spherical_dimension_positive _ r.isSpherical σ
    change σ D = _ at ey
    rw [ratio,map_mul,ex] at ey
    refine ⟨y/x,div_pos hy hx,?_⟩
    rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr hx.ne'),mul_comm,ey]
  · have nz : d ≠ 0 := left_ne_zero_of_mul (show d * (a) ≠ 0 by
      rw [← ratio]
      exact sphericalGlobalDimension_ne_zero _ r.isSpherical)
    apply smul_right_injective _ nz
    dsimp only
    rw [← eq,ratio,mul_smul]

include nd in
/-- The two S-matrix identities for restriction and projected induction.
The second matrix is the transpose by the free–forgetful adjunction. -/
theorem sMatrix_restriction :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    S * B = (a) • (B * (b).sMatrix ℂ) ∧
    Bᵀ * S = (a) • ((b).sMatrix ℂ * Bᵀ) := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have e := (branch_normalization A h r ht nd).2
  refine ⟨e, ?_⟩
  have symm : (S)ᵀ = S := Matrix.ext fun i j => r.sMatrix_comm ℂ j i
  have loc : ((b).sMatrix ℂ)ᵀ = (b).sMatrix ℂ := Matrix.ext fun i j => (b).sMatrix_comm ℂ j i
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul,symm,loc] using congrArg Matrix.transpose e

include nd in
/-- Categorical dimension of the underlying object of a local simple. -/
theorem branch_dimension_sum (j : J) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ∑ i : I, ribbonSimpleDimension r i * B i j = (a) * ribbonSimpleDimension (b) j := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have e := congrArg (fun M : Matrix I J ℂ => M (u) j) (sMatrix_restriction A h r ht nd).1
  dsimp only [Matrix.smul_apply,smul_eq_mul] at e
  rw [branch_vacuum,Matrix.mul_apply] at e
  simp only [sMatrix_vacuum_over] at e
  exact e

end CatLib.LocalModules
