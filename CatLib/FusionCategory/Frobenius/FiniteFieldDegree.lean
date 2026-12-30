/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:11:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineFrobenius
public import CatLib.FusionCategory.Frobenius.ProcyclicFrobenius

/-! # The absolute Galois group of a finite field

We use CatLib's model of the profinite integers. Arithmetic Frobenius
generates by the fixed field theorem. Extensions of every positive
degree separate its profinite powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Multiplicative Set
variable {k : Type} [Field k] [Finite k]
abbrev Absolute (k : Type) [Field k] := Gal(AlgebraicClosure k / k)

open Polynomial in
theorem finite_range {R : Type} [CommRing R] [IsDomain R]
    (i : k →+* R) {x : R} (hx : x ^ Nat.card k = x) : ∃ y, i y = x := by
  let := Fintype.ofFinite k
  let f : k[X] := X ^ Fintype.card k - X
  have sp : f.Splits := by
    unfold f
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
    exact Finset.card_univ
  have ne : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card
  apply sp.mem_range_of_isRoot ne (i := i)
  rw [Nat.card_eq_fintype_card] at hx
  simp [IsRoot.def,f,hx]

def arithmetic (k : Type) [Field k] [Finite k] : Absolute k :=
  let := Fintype.ofFinite k
  FiniteField.frobeniusAlgEquivOfAlgebraic k _

theorem arithmetic_pow (n : ℕ) (x : AlgebraicClosure k) :
    (arithmetic k ^ n) x = x ^ (Nat.card k ^ n) := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card,AlgEquiv.coe_pow]
  exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate k _ n) x

theorem absolute_surjective {φ : ProInt →ₜ* Absolute k}
    (h : φ frobenius = arithmetic k) : Function.Surjective φ := by
  let H : ClosedSubgroup (Absolute k) :=
    ⟨φ.toMonoidHom.range,(isCompact_range φ.continuous).isClosed⟩
  intro g
  change g ∈ H.toSubgroup
  rw [← InfiniteGalois.fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have e := (IntermediateField.mem_fixedField_iff _ x).mp hx _ (show arithmetic k ∈ H from
    ⟨frobenius,h⟩)
  have p : x ^ Nat.card k = x := by
    simpa only [pow_one] using (arithmetic_pow 1 x).symm.trans (by rw [pow_one]; exact e)
  obtain ⟨a,rfl⟩ := finite_range (algebraMap k _) p
  exact g.commutes _

theorem order_test {E : Type} [Field E] [Finite E] [Algebra k E]
    (i : E →ₐ[k] AlgebraicClosure k) {n : ℕ} (h : ∀ x : E, (arithmetic k^n) (i x) = i x) :
    Module.finrank k E ∣ n := by
  let := Fintype.ofFinite k
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,orderOf_dvd_iff_pow_eq_one]
  ext x
  apply i.injective
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    AlgEquiv.one_apply,map_pow]
  have e := h x
  rw [arithmetic_pow,Nat.card_eq_fintype_card] at e
  exact e

theorem absolute_injective {φ : ProInt →ₜ* Absolute k}
    (h : φ frobenius = arithmetic k) : Function.Injective φ := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  by_contra bad
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := z)).isOpen_compl (show (1 : ProInt) ≠ z from Ne.symm bad)
  let π := QuotientGroup.mk' N.toSubgroup
  let m := orderOf (π frobenius)
  have : NeZero m := ⟨(orderOf_pos _).ne'⟩
  obtain ⟨t,ht⟩ := CharP.exists k
  let := Fintype.ofFinite k
  have : Fact t.Prime := ⟨(FiniteField.card k t).choose_spec.1⟩
  let E := FiniteField.Extension k t m
  let i : E →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let C := {w : ProInt | ∀ x : E, φ w (i x) = i x}
  have op : IsOpen C := by
    unfold C
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun x =>
      ((generic_locally_constant (K := k) (i x)).comp_continuous φ.continuous).isOpen_fiber _
  have openCoset : IsOpen {w : ProInt | z⁻¹ * w ∈ N} :=
    N.isOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨a,r,u⟩ := (incl_dense (Multiplicative ℤ)).exists_mem_open
    (op.inter openCoset) ⟨z,fun x => by rw [hz]; rfl,by simp⟩
  rw [← frobenius_zpow] at u
  change ∀ x : E, φ (incl _ a) (i x) = i x at r
  rw [← frobenius_zpow,map_zpow,h] at r
  have dz : m ∣ a.toAdd.natAbs := by
    rw [← FiniteField.finrank_extension k t m]
    apply order_test i
    intro x
    rcases Int.natAbs_eq a.toAdd with e | e
    · rw [e,zpow_natCast] at r
      exact r x
    have eq : (arithmetic k ^ a.toAdd)⁻¹ (i x) = i x := by
      exact (arithmetic k ^ a.toAdd).symm_apply_eq.mpr (r x).symm
    rw [e,zpow_neg,inv_inv,zpow_natCast] at eq
    exact eq
  have pw : π (frobenius ^ a.toAdd) = 1 := by
    rw [map_zpow,← orderOf_dvd_iff_zpow_eq_one,← dvd_abs,← Int.natCast_natAbs]
    exact Int.natCast_dvd_natCast.mpr dz
  have eq : π (z⁻¹ * frobenius ^ a.toAdd) = 1 := (QuotientGroup.eq_one_iff _).mpr u
  rw [map_mul,map_inv,pw,mul_one,inv_eq_one] at eq
  exact sub ((QuotientGroup.eq_one_iff _).mp eq) rfl

/-- Identify the profinite integers using arithmetic Frobenius. -/
theorem absolute_equiv (k : Type) [Field k] [Finite k] :
    ∃ e : ProInt ≃ₜ* Absolute k, e frobenius = arithmetic k := by
  obtain ⟨φ,u⟩ := extend_compact (zpowersHom _ (arithmetic k))
  have h : φ frobenius = arithmetic k := (u _).trans (zpow_one _)
  let e := MulEquiv.ofBijective φ ⟨absolute_injective h,absolute_surjective h⟩
  let H := e.toEquiv.toHomeomorphOfContinuousClosed φ.continuous φ.continuous.isClosedMap
  exact ⟨⟨e,φ.continuous,H.continuous_symm⟩,h⟩

def profinitePower (k : Type) [Field k] [Finite k] : ProInt ≃ₜ* Absolute k :=
  (absolute_equiv k).choose

theorem profinitePower_at (n : ℕ) (x : AlgebraicClosure k) :
    profinitePower k (frobenius ^ n) x = x ^ (Nat.card k ^ n) := by
  rw [map_pow,profinitePower,(absolute_equiv k).choose_spec,arithmetic_pow]

end CatLib.Frobenius.External.Companion.Affine
