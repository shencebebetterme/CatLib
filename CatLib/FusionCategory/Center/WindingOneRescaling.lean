/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:22:33 +08:00
-/
module

public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.Modular.IndicatorCongruence

/-! # Coprime winding rescaling at the twist period

The winding-one formula places the actual trace in the smaller twist field,
while the rotation itself can have order as large as the degree times the
twist period. A cyclotomic automorphism fixing the smaller field therefore
leaves the indicator unchanged under the admissible rescalings of its winding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory IntermediateField
open scoped Classical IntermediateField ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist) {N : ℕ} [NeZero N]
  (period : ∀ i,twistScalar ℂ r i ^ N=1)
local notation "L" => SimpleClass (Center C)

include hs period
/-- Winding one in any positive degree belongs to the field of the twists. -/
theorem windingOne_mem_twistField (i : L) (Y : C) (m : ℕ) :
    generalizedIndicator p r ht i Y m 1 ∈ indicatorValueField ℂ N := by
  let := FusionCategory.ofExisting ℂ C
  let K := indicatorValueField ℂ N
  let ζ := Complex.exp (2*Real.pi*Complex.I/N)
  have root : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ (NeZero.ne N)
  have small : ℚ⟮ζ⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.mpr
    (subset_adjoin ℚ _ root.pow_eq_one)
  rw [centerWindingOneFormula p hs r ht]
  apply K.sum_mem
  intro j _
  exact K.mul_mem (conj_mem_indicatorValueField (small
    (normalized_sMatrix_mem_twistLevelField p hs r ht period root j i)))
    (K.mul_mem (K.toSubalgebra.pow_mem (subset_adjoin ℚ _ (period j)) (m+1:ℕ)) (K.natCast_mem _))

omit hs [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
/-- Any winding with trace in the smaller twist field is invariant under
admissible integral rescaling, including negative windings and powers. -/
theorem twistField_rescale (i : L) (Y : C) (m : ℕ) (l k : ℤ)
    (mem : generalizedIndicator p r ht i Y m l ∈ indicatorValueField ℂ N)
    (cop : IsCoprime ((m+1:ℕ):ℤ) k) (fixes : k≡1 [ZMOD (N:ℤ)]) :
    generalizedIndicator p r ht i Y m l = generalizedIndicator p r ht i Y m (l*k) := by
  let U := generalizedRotationUnit p r ht i Y m
  let M := (m+1)*N
  have pos : 0<M := Nat.mul_pos (Nat.succ_pos _) (NeZero.pos N)
  let : NeZero M := ⟨pos.ne'⟩
  let n := (k:ZMod M).val
  have cn : (n:ZMod M) = k := ZMod.natCast_zmod_val _
  have parity : (n:ℤ)≡k [ZMOD (M:ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ M).mp (by simpa using cn)
  have dv : N∣M := dvd_mul_left _ _
  have nf : n≡1 [MOD N] := Int.natCast_modEq_iff.mp ((parity.of_dvd (by exact_mod_cast dv)).trans fixes)
  obtain ⟨t,h⟩ := fixes.dvd
  have bez : IsCoprime (N:ℤ) k := ⟨t,1,by linear_combination -h⟩
  have cp : IsCoprime (M:ℤ) k := by
    simpa only [M,Nat.cast_mul] using cop.mul_left bez
  have iz : IsUnit (k:ZMod M) := isCoprime_zero_left.mp (by
    simpa using cp.map (Int.castRingHom (ZMod M)))
  have nc : M.Coprime n := ((ZMod.isUnit_iff_coprime n M).mp (cn ▸ iz)).symm
  have full : U^M = 1 := generalizedRotationUnit_pow_period p r ht i Y m (period i)
  have full' : (U^l)^M=1 := by
    rw [←zpow_natCast (U^l),←zpow_mul,mul_comm,zpow_mul,zpow_natCast,full,one_zpow]
  have power : (U^l)^(n:ℤ)=(U^l)^k := zpow_eq_zpow_iff_modEq.mpr
    (parity.of_dvd (by exact_mod_cast orderOf_dvd_of_pow_eq_one full'))
  change LinearMap.trace ℂ _ (U^l).val ∈ _ at mem
  have eq := finite_order_trace_rescale dv nc nf (U^l).val
    (show (U^l).val^M=1 by simpa using congrArg Units.val full') 1 (by simpa using mem)
  change LinearMap.trace ℂ _ (U^l).val = LinearMap.trace ℂ _ (U^(l*k)).val
  rw [zpow_mul,←power]
  simpa only [zpow_natCast,pow_one,one_mul,Units.val_pow_eq_pow_val] using eq.symm

/-- The coprime rescaling step of the primitive-row argument, for both
orientations of every positive degree. -/
theorem windingOne_rescale (i : L) (Y : C) (m : ℕ) (k : ℤ)
    (cop : IsCoprime ((m+1:ℕ):ℤ) k) (fixes : k≡1 [ZMOD (N:ℤ)]) :
    generalizedIndicator p r ht i Y m 1 = generalizedIndicator p r ht i Y m k ∧
    generalizedIndicator p r ht i Y m (-1) = generalizedIndicator p r ht i Y m (-k) := by
  have positive := windingOne_mem_twistField p hs r ht period i Y m
  have negative := conj_mem_indicatorValueField positive
  rw [generalizedIndicator_conj_one p r ht i Y m (period i)] at negative
  exact ⟨by simpa only [one_mul] using twistField_rescale p r ht period i Y m 1 k positive cop fixes,
    by simpa only [neg_one_mul] using twistField_rescale p r ht period i Y m (-1) k negative cop fixes⟩

end CatLib.FusionCenter
