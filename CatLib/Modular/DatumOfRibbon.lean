/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:03:30 +08:00
-/
module

public import CatLib.Modular.Categorification
public import CatLib.Modular.ProjectiveActionOver

/-! # From a modular category to its integral modular datum

The simultaneous Hopf-link characters map the Grothendieck ring to functions
on simple labels. Nonsingularity of the S-matrix gives injectivity in
characteristic zero. Transporting the fusion basis to this image gives the
integral row ring of EGNO 8.17.2, together with its categorification.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section Transport
variable {ι A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)

/-- Move the positive integral basis across a ring equivalence, keeping its labels. -/
def PositiveBasis.map (b : PositiveBasis ι A) : PositiveBasis ι B where
  basis := b.basis.map e.toIntAlgEquiv.toLinearEquiv
  mul_nonneg i j l := by
    change 0 ≤ b.basis.repr (e.symm (e (b.basis i) * e (b.basis j))) l
    rw [← map_mul, e.symm_apply_apply]
    exact b.mul_nonneg i j l
  one_nonneg i := by
    change 0 ≤ b.basis.repr (e.symm 1) i
    rw [map_one]
    exact b.one_nonneg i

/-- The functional summing coordinates on the support of the unit is preserved. -/
theorem PositiveBasis.map_tau (b : PositiveBasis ι A) (x : A) :
    (b.map e).tau (e x) = b.tau x := by
  have h : (b.map e).tau.comp e.toIntAlgEquiv.toLinearMap = b.tau := by
    apply b.basis.ext
    intro i
    change (b.map e).tau ((b.map e).basis i) = b.tau (b.basis i)
    rw [PositiveBasis.tau_basis, PositiveBasis.tau_basis]
    change (if b.basis.repr (e.symm 1) i = 0 then 0 else 1 : ℤ) = _
    rw [map_one]
  exact DFunLike.congr_fun h x

/-- Transport a based ring along `e`, conjugating the anti-isomorphism
and retaining the original involution on labels. -/
def BasedRingData.map (b : BasedRingData ι A) : BasedRingData ι B where
  toPositiveBasis := b.toPositiveBasis.map e
  dual := b.dual
  dual_involutive := b.dual_involutive
  anti := e.symm.trans (b.anti.trans (RingEquiv.op e))
  anti_basis i := by
    change e (b.anti (e.symm (e (b.basis i)))).unop = e (b.basis (b.dual i))
    rw [e.symm_apply_apply, b.anti_basis]
  tau_mul i j := by
    change (b.toPositiveBasis.map e).tau (e (b.basis i) * e (b.basis j)) = _
    rw [← map_mul, PositiveBasis.map_tau, b.tau_mul]

end Transport

namespace FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C)

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "u" => fusionUnitClass (C := C) k

/-- Evaluate a virtual object at every Hopf-link character. On a simple
`i` this is the normalized row `j ↦ S i j / d j`. -/
def normalizedRowMap : GrothendieckRing C →+* (L → k) where
  toFun x j := hopfLinkCharacterOver k r j x
  map_one' := by funext j; exact map_one _
  map_zero' := by funext j; exact map_zero _
  map_add' x y := by funext j; exact map_add _ _ _
  map_mul' x y := by funext j; exact map_mul _ _ _

theorem normalizedRowMap_simple (i j : L) :
    normalizedRowMap k r (GrothendieckRing.of i.rep) j = S i j / S u j := by
  change hopfLinkCharacterOver k r j (GrothendieckRing.of i.rep) = _
  rw [hopfLinkCharacter_simple_over, r.sMatrix_comm k j i, sMatrix_vacuum_over,
    ribbonTrace_id_eq_ribbonSimpleDimensionOver]

/-- Clearing the denominator of the character at `j` gives the corresponding
coordinate of `S` times the multiplicity column. -/
theorem sMatrix_mulVec_simpleBasis (x : GrothendieckRing C) (j : L) :
    (S *ᵥ (fun i => ((simpleBasis k).repr x i : k))) j =
      normalizedRowMap k r x j * d j := by
  let b := simpleBasis (C := C) k
  change ∑ i, S j i * (b.repr x i : k) = hopfLinkCharacterOver k r j x * d j
  conv_rhs => arg 1; rw [← b.sum_repr x]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, show b i = _ from simpleBasis_apply k i,
    hopfLinkCharacter_simple_over, ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  have nz := ribbonSimpleDimensionOver_ne_zero k r j
  field_simp

variable [CharZero k] (hm : r.IsModular k)

include hm in
/-- In characteristic zero the Hopf-link characters separate integral virtual
objects, by injectivity of the S-matrix on the scalar extension. -/
theorem normalizedRowMap_injective : Function.Injective (normalizedRowMap k r) := by
  intro x y h
  have eq : (fun i => ((simpleBasis k).repr x i : k)) =
      (fun i => ((simpleBasis k).repr y i : k)) := by
    apply Matrix.mulVec_injective_of_isUnit (isUnit_sMatrix_over k r hm)
    funext j
    rw [sMatrix_mulVec_simpleBasis, sMatrix_mulVec_simpleBasis, h]
  apply (simpleBasis k).repr.injective
  ext i
  exact Int.cast_injective (α := k) (congrFun eq i)

/-- The integral normalized row ring is the image of the simultaneous
character map. This equivalence remembers the integral lattice. -/
def normalizedRowEquiv (hm : r.IsModular k) :
    GrothendieckRing C ≃+* (normalizedRowMap k r).range :=
  RingEquiv.ofBijective (normalizedRowMap k r).rangeRestrict
    ⟨fun _ _ h => normalizedRowMap_injective k r hm (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

/-- The based ring whose basis consists of the actual normalized rows. -/
def normalizedRowBasis (hm : r.IsModular k) : BasedRingData L (normalizedRowMap k r).range :=
  (fusionBasedRingData (C := C) k).map
    ((grothendieckFusionEquiv (C := C) k).symm.trans (normalizedRowEquiv k r hm))

theorem normalizedRowBasis_apply (i : L) :
    (normalizedRowBasis k r hm).basis i =
      normalizedRowEquiv k r hm (GrothendieckRing.of i.rep) := by
  change normalizedRowEquiv k r hm (simpleBasis k i) = _
  rw [simpleBasis_apply]

omit [CharZero k] in
include hm in
/-- The double S-transformation commutes with the inverse twists, since it
acts by a scalar times duality and the ribbon twist is invariant under duality. -/
theorem sMatrix_square_commute_inverseTwist :
    Commute (S ^ 2) (Matrix.diagonal (fun i : L => (twistScalar k r i)⁻¹)) := by
  unfold Commute SemiconjBy
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, pow_two, sMatrix_square_over k r hm]
  by_cases e : i = fusionDualClass k j
  · subst i
    simp [ribbonTwist_dual_over, mul_comm]
  · simp [e]

/-- EGNO 8.17.2. A modular ribbon structure determines a modular datum over the
original field. The diagonal part is the inverse of the twist, as in §8.17. -/
def modularDatumOfRibbon (hm : r.IsModular k) : ModularDatum k L where
  vacuum := u
  «S» := r.sMatrix k
  T i := (Vafa.twistUnit k r i)⁻¹
  symmetric := by ext i j; exact r.sMatrix_comm k j i
  dim_ne_zero i := by rw [sMatrix_vacuum_over]; exact ribbonSimpleDimensionOver_ne_zero k r i
  dim_vacuum := by rw [sMatrix_vacuum_over, ribbonDimension_vacuum_over]
  rowRing := (normalizedRowMap k r).range
  based := normalizedRowBasis k r hm
  basis_apply i j := by
    rw [normalizedRowBasis_apply]
    exact normalizedRowMap_simple k r i j
  dim_dual i := by
    change S u (fusionDualClass k i) = S u i
    rw [sMatrix_vacuum_over, sMatrix_vacuum_over, ribbonSimpleDimension_dual_over]
  invertible_S := isUnit_sMatrix_over k r hm
  T_vacuum := by
    rw [inv_eq_one]
    apply Units.ext
    exact twistScalar_vacuum_over k r
  cubic := by
    have nz : positiveGaussSum k r * negativeGaussSum k r ≠ 0 :=
      (positive_mul_negativeGaussSum k r hm).symm ▸ ribbonGlobalDimension_ne_zero_over k r hm
    refine ⟨Units.mk0 _ (right_ne_zero_of_mul nz), ?_⟩
    simp only [Units.val_inv_eq_inv_val]
    exact sMatrix_mul_inverseTwist_cube_over k r hm
  commute_sq := by
    simp only [Units.val_inv_eq_inv_val]
    exact sMatrix_square_commute_inverseTwist k r hm

/-- The original category realizes its modular datum via the inverse of
the character map, with the identity bijection on simple classes. -/
def categorificationOfRibbon (hm : r.IsModular k) :
    (modularDatumOfRibbon k r hm).Categorification C where
  ringEquiv := (normalizedRowEquiv k r hm).symm
  indices := Equiv.refl _
  on_basis i := by
    change (normalizedRowEquiv k r hm).symm ((normalizedRowBasis k r hm).basis i) =
      GrothendieckRing.of i.rep
    rw [normalizedRowBasis_apply, RingEquiv.symm_apply_apply]
  ribbon := r
  modular := hm
  sMatrix_eq _ _ := rfl
  twist_eq i := by
    change r.θ.hom.app i.rep = (((Vafa.twistUnit k r i)⁻¹)⁻¹ : kˣ).val • 𝟙 i.rep
    rw [inv_inv]
    exact (twistScalar_smul_id k r i).symm

end FusionCenter
end CatLib
