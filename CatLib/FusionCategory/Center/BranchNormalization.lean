/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:57:31 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchGauss
public import CatLib.Modular.NormalizedActionOver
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

/-- Over the complex numbers conjugating the link reverses the first strand. -/
theorem inverseLinkS_eq_dualSMatrix (D : ℂ) :
    inverseLinkS r D = D⁻¹ • TensorCategory.dualSMatrix ℂ r.θ := by
  rw [inverseLinkS, dualSMatrix_eq_over]
  exact congrArg (D⁻¹ • ·) (Matrix.ext fun i j => (sMatrix_dual_left r i j).symm)

/-- Equation (4.1) in the convention with positive twists. -/
theorem positiveTwist_relations (hm : r.IsModular ℂ) {D ζ : ℂ}
    (sq : D^2 = ∑ i : SimpleClass C, ribbonSimpleDimension r i ^ 2)
    (cube : ζ^3 = ribbonGaussSum r / D) :
    inverseLinkS r D ^ 4 = 1 ∧
    (inverseLinkS r D * positiveTwistT r ζ) ^ 3 = inverseLinkS r D ^ 2 := by
  rw [inverseLinkS_eq_dualSMatrix]
  have h := hm.normalized_relations_of_roots ℂ (D := D) (ζ := ζ)
    (sq.trans (premodularDim_eq_sum_over ℂ r).symm)
    (cube.trans (congrArg (· / D) (gaussSum_eq_positive ℂ r).symm))
  exact h.symm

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
  have m := r.isModular_of_isMugerNondegenerate ℂ nd
  have n := (b).isModular_of_isMugerNondegenerate ℂ (nondegenerate ℂ A h nd)
  obtain ⟨e, f, g, q⟩ := normalized_branching_over ℂ A h r ht m n
    (sMatrix_restriction A h r ht nd).1 D ζ
  rw [inverseLinkS_eq_dualSMatrix, inverseLinkS_eq_dualSMatrix]
  exact ⟨e, g, f, q⟩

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
