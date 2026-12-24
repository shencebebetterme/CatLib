/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:57:31 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchGauss
public import CatLib.Modular.ProjectiveActionOver
public import CatLib.Modular.MugerNondegeneracy

/-! # Compatible normalizations of the two modular actions

With positive twists the Hopf link uses inverse crossings. This is
the complex conjugate of CatLib's positive Hopf link. We allow either
square root of the dimension and every compatible cube root.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped ComplexConjugate Classical Matrix
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)

def inverseLinkS (D : ℂ) : Matrix (SimpleClass C) (SimpleClass C) ℂ :=
  D⁻¹ • (r.sMatrix ℂ).map conj

def positiveTwistT (ζ : ℂ) : Matrix (SimpleClass C) (SimpleClass C) ℂ :=
  ζ⁻¹ • Matrix.diagonal (twistScalar ℂ r)

/-- Equation (4.1) in the convention with positive twists. -/
theorem positiveTwist_relations (hm : r.IsModular ℂ) {D ζ : ℂ}
    (sq : D^2 = ∑ i : SimpleClass C, ribbonSimpleDimension r i ^ 2)
    (cube : ζ^3 = ribbonGaussSum r / D) :
    inverseLinkS r D ^ 4 = 1 ∧
    (inverseLinkS r D * positiveTwistT r ζ) ^ 3 = inverseLinkS r D ^ 2 := by
  have nd := nondegenerate_reverse (r.isMugerNondegenerate_of_isModular ℂ hm)
  have nz : D ≠ 0 := fun e => ribbonGlobalDimension_ne_zero_over ℂ r hm
    (sq.symm.trans (by simp [e]))
  have gn := gaussSum_ne_zero r hm
  let v := r.reverse
  have s : (letI := reverseBraiding C; v.sMatrix ℂ) = (r.sMatrix ℂ).map conj :=
    Matrix.ext (reverseRibbon_sMatrix r)
  have t : (letI := reverseBraiding C; fun i => (twistScalar ℂ v i)⁻¹) = twistScalar ℂ r :=
    funext fun i => (congrArg Inv.inv (reverseRibbon_twist r i)).trans (inv_inv _)
  have d : (letI := reverseBraiding C; ∑ i : SimpleClass C, ribbonSimpleDimensionOver ℂ v i ^ 2) =
      D^2 := by
    rw [sq]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (reverseRibbon_dimension r i)
  have g : (letI := reverseBraiding C; negativeGaussSum ℂ v) = ribbonGaussSum r :=
    Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (congrFun t i)
      (congrArg (· ^ 2) (reverseRibbon_dimension r i))
  have m := (letI := reverseBraiding C; letI := BraidedFusionCategory.ofExisting ℂ C
    v.isModular_of_isMugerNondegenerate ℂ nd)
  have four := (letI := reverseBraiding C; sMatrix_pow_four_over ℂ v m)
  have three := (letI := reverseBraiding C; sMatrix_mul_inverseTwist_cube_over ℂ v m)
  rw [s,d] at four
  rw [s,t,g] at three
  unfold inverseLinkS positiveTwistT
  constructor
  · rw [smul_pow,four,smul_smul,← pow_mul,inv_pow,inv_mul_cancel₀ (pow_ne_zero 4 nz),one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul,smul_smul,smul_pow,three,smul_smul,smul_pow]
    congr 1
    rw [mul_pow,inv_pow ζ,cube]
    field_simp

end CatLib.FusionCenter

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

include nd

/-- Transport any choice of the two roots. In particular, no further
choice of a cube root is required in the category of local modules. -/
theorem local_roots {D ζ : ℂ} (sq : D^2 = ∑ i : I, ribbonSimpleDimension r i ^ 2)
    (cube : ζ^3 = ribbonGaussSum r / D) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    (D / (a))^2 = ∑ j : J, ribbonSimpleDimension (b) j ^ 2 ∧
    ζ^3 = ribbonGaussSum (b) / (D / (a)) := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  obtain ⟨x,hx,ex⟩ := algebra_dimension_positive A h r ht nd
  have nz : (a) ≠ 0 := by rw [ex]; exact Complex.ofReal_ne_zero.mpr hx.ne'
  constructor
  · rw [div_pow,sq,globalDimension_restriction A h r ht nd,mul_div_cancel_left₀ _ (pow_ne_zero _ nz)]
  · rw [cube,gaussSum_restriction A h r ht nd,div_div_eq_mul_div,mul_comm (a)]

/-- Both generators intertwine restriction and projected induction in
the positive-twist convention of (4.1). -/
theorem normalized_branching (D ζ : ℂ) :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    inverseLinkS r D * B = B * inverseLinkS (b) (D / (a)) ∧
    Bᵀ * inverseLinkS r D = inverseLinkS (b) (D / (a)) * Bᵀ ∧
    positiveTwistT r ζ * B = B * positiveTwistT (b) ζ ∧
    Bᵀ * positiveTwistT r ζ = positiveTwistT (b) ζ * Bᵀ := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have real (i : I) (j : J) : conj (B i j) = B i j := map_natCast _ _
  have e : inverseLinkS r D * B = B * inverseLinkS (b) (D / (a)) := by
    obtain ⟨x,_,ex⟩ := algebra_dimension_positive A h r ht nd
    ext i j
    have z := congrArg (fun M : Matrix I J ℂ => conj (M i j))
      (sMatrix_restriction A h r ht nd).1
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_sum,real,
      ex,Complex.conj_ofReal] at z
    rw [inverseLinkS,inverseLinkS, Matrix.smul_mul,Matrix.mul_smul]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.map_apply,z,ex]
    rw [inv_div,div_eq_inv_mul,mul_assoc]
  have f : positiveTwistT r ζ * B = B * positiveTwistT (b) ζ := by
    rw [positiveTwistT,positiveTwistT,Matrix.smul_mul,Matrix.mul_smul]
    exact congrArg (ζ⁻¹ • ·) (twist_restriction_matrix ℂ A h r ht)
  refine ⟨e,?_,f,?_⟩
  · have symm : (inverseLinkS r D)ᵀ = inverseLinkS r D :=
      Matrix.ext fun i j => congrArg (fun z : ℂ => D⁻¹ • conj z) (r.sMatrix_comm ℂ j i)
    have loc : (inverseLinkS (b) (D / (a)))ᵀ = inverseLinkS (b) (D / (a)) :=
      Matrix.ext fun i j => congrArg (fun z : ℂ => (D / (a))⁻¹ • conj z) ((b).sMatrix_comm ℂ j i)
    simpa only [Matrix.transpose_mul,symm,loc] using congrArg Matrix.transpose e
  · simpa only [Matrix.transpose_mul,positiveTwistT,Matrix.transpose_smul,Matrix.diagonal_transpose]
      using congrArg Matrix.transpose f

omit nd [Fintype I] [Fintype J] in
/-- The transpose records the free-module coefficients at local simples. -/
theorem branch_induction (i : I) (j : J) :
    (B)ᵀ j i = (Module.finrank ℂ ((rightModuleMonad A).free.obj i.rep ⟶ j.rep.obj) : ℂ) :=
  congrArg (Nat.cast : ℕ → ℂ)
    (adjointHomLinearEquiv ℂ (RightModules.freeAdjunction A) i.rep j.rep.obj).finrank_eq

omit nd in
/-- Kirillov–Ostrik Theorem 4.5 starting from the rigid algebra of
Definition 1.11 and a modular ambient ribbon. -/
theorem branching_of_rigid [IsCommMonObj A] (hm : r.IsModular ℂ)
    (hc : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    (ε : A ⟶ 𝟙_ C) [IsIso (FrobeniusPairing.toDual ε)] (nz : (a) ≠ 0)
    {D ζ : ℂ} (sq : D^2 = ∑ i : I, ribbonSimpleDimension r i ^ 2)
    (cube : ζ^3 = ribbonGaussSum r / D) :
    let e := etale_of_rigid A r ht hc ε nz
    letI := braidedFusion ℂ A e
    letI := (braidedFusion ℂ A e).rigid
    let l := ribbon ℂ A e r ht
    l.IsModular ℂ ∧ (D / (a))^2 = ∑ j : J, ribbonSimpleDimension l j ^ 2 ∧
      ζ^3 = ribbonGaussSum l / (D / (a)) ∧
      inverseLinkS r D * B = B * inverseLinkS l (D / (a)) ∧
      Bᵀ * inverseLinkS r D = inverseLinkS l (D / (a)) * Bᵀ ∧
      positiveTwistT r ζ * B = B * positiveTwistT l ζ ∧
      Bᵀ * positiveTwistT r ζ = positiveTwistT l ζ * Bᵀ := by
  let e := etale_of_rigid A r ht hc ε nz
  let := braidedFusion ℂ A e
  let := (braidedFusion ℂ A e).rigid
  have n := r.isMugerNondegenerate_of_isModular ℂ hm
  have roots := local_roots A e r ht n sq cube
  exact ⟨(ribbon ℂ A e r ht).isModular_of_isMugerNondegenerate ℂ (nondegenerate ℂ A e n),
    roots.1,roots.2,normalized_branching A e r ht n D ζ⟩

end CatLib.LocalModules
