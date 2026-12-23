/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:41:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Properties
public import CatLib.HopfAlgebra.QuasiExponent.PointedAntipode
public import CatLib.HopfAlgebra.GroupLikeEmbedding

/-! # The exponent obstruction from a nontrivial skew primitive

No eigenvector or splitting field is needed. Project the right leg of the
coproduct to the identity coefficient and reduce the left leg modulo
grouplikes. Every surviving summand is the original skew primitive.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open TaftWilson
open scoped Classical
local notation "G" => GroupLike k H
local notation "U" => groupLikeSpan k H
variable (g : GroupLike k H) {x : H}

theorem shift_skew (hx : IsSkewPrimitiveElem k g.val 1 x) :
    shift k H x = g.val * x * (g⁻¹).val := by
  have h := QuasiExponent.square_skew k H g 1 hx
  change antipode k (antipode k x) = _ at h
  have e := congrArg (shift k H) h
  rw [map_mul,map_mul,shift_groupLike k H (GroupLike.isGroupLikeElem_val _),
    shift_groupLike k H (GroupLike.isGroupLikeElem_val _)] at e
  simp only [one_mul,inv_one] at e
  have a : shift k H (antipode k (antipode k x)) = x := by simp [shift_apply]
  rw [a] at e
  conv_rhs => rw [e,← mul_assoc,← mul_assoc,← GroupLike.val_mul,mul_inv_cancel,
    GroupLike.val_one,one_mul,mul_assoc,← GroupLike.val_mul,mul_inv_cancel,
    GroupLike.val_one,mul_one]

theorem shift_skew_pow (hx : IsSkewPrimitiveElem k g.val 1 x) (n : ℕ) :
    (shift k H ^ n) x = (g^n).val * x * ((g^n)⁻¹).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,map_mul,map_mul,
      shift_groupLike k H (GroupLike.isGroupLikeElem_val _),
      shift_groupLike k H (GroupLike.isGroupLikeElem_val _),shift_skew k H g hx,pow_succ g]
    simp only [mul_inv_rev,GroupLike.val_mul,mul_assoc]

theorem skew_power (hx : IsSkewPrimitiveElem k g.val 1 x) (n : ℕ) :
    (power k H n).ofConv x =
      ∑ i ∈ Finset.range n, (g^i).val * ((shift k H ^ i) x) := by
  induction n with
  | zero => rw [power_zero,hx.counit_eq_zero,zero_smul,Finset.range_zero,Finset.sum_empty]
  | succ n ih =>
    rw [QuasiExponent.power_add k H n 1,power_one,LinearMap.convMul_apply,
      hx.comul_eq_tmul_add_tmul,map_add,map_add,TensorProduct.map_tmul,TensorProduct.map_tmul,
      LinearMap.mul'_apply,LinearMap.mul'_apply]
    change (power k H n).ofConv g.val * ((shift k H ^ n) x) +
      (power k H n).ofConv x * ((shift k H ^ n) 1) = _
    rw [map_one,mul_one,ih,groupLike_power k H g.isGroupLikeElem_val,Finset.sum_range_succ,
      GroupLike.val_pow,add_comm]

/-- Projection at the identity in the second leg, modulo grouplikes in the first. -/
def selectOne : H →ₗ[k] H ⧸ (U) :=
  (U).mkQ ∘ₗ finiteRational.contract H (groupLikeDelta (1 : G)).ofConv ∘ₗ comul

omit [FiniteDimensional k H] in
theorem select_mul (hx : IsSkewPrimitiveElem k g.val 1 x) (a b : G) :
    selectOne k H (a.val * x * b.val) =
      if a*b = 1 then (U).mkQ (a.val * x * b.val) else 0 := by
  rw [selectOne,LinearMap.comp_apply,LinearMap.comp_apply,Bialgebra.comul_mul,
    Bialgebra.comul_mul,hx.comul_eq_tmul_add_tmul,
    a.isGroupLikeElem_val.comul_eq_tmul_self,b.isGroupLikeElem_val.comul_eq_tmul_self,
    mul_add,add_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,map_add,finiteRational.contract_tmul,
    mul_one,map_smul]
  rw [← GroupLike.val_mul a g,← GroupLike.val_mul, mkQ_groupLike,smul_zero,zero_add,
    ← GroupLike.val_mul a b,groupLikeDelta_apply]
  split <;> simp

theorem select_term (hx : IsSkewPrimitiveElem k g.val 1 x) (i : ℕ) :
    selectOne k H ((g^i).val * ((shift k H ^ i) x)) =
      if g^i = 1 then (U).mkQ x else 0 := by
  rw [shift_skew_pow k H g hx,← mul_assoc,← mul_assoc,← GroupLike.val_mul,
    select_mul k H g hx,mul_inv_cancel_right]
  split
  · rename_i e
    rw [e]
    simp
  rfl

/-- Only multiples of the order of g survive the projection. -/
theorem select_power (hx : IsSkewPrimitiveElem k g.val 1 x) (n : ℕ) :
    selectOne k H ((power k H n).ofConv x) =
      (((Finset.range n).filter fun i => g^i = 1).card : k) • (U).mkQ x := by
  rw [skew_power k H g hx,map_sum]
  simp_rw [select_term k H g hx]
  rw [← Finset.sum_filter,Finset.sum_const,Nat.cast_smul_eq_nsmul]

theorem select_blocks (hx : IsSkewPrimitiveElem k g.val 1 x) (r : ℕ) :
    selectOne k H ((power k H (orderOf g * r)).ofConv x) = (r:k) • (U).mkQ x := by
  let : Finite (G) := finite_groupLike k H
  have pos := orderOf_pos g
  rw [select_power k H g hx]
  have e : ((Finset.range (orderOf g * r)).filter fun i => g^i = 1) =
      (Finset.range r).image (fun i => orderOf g * i) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image,← orderOf_dvd_iff_pow_eq_one]
    constructor
    · rintro ⟨le,⟨j,rfl⟩⟩
      exact ⟨j,(Nat.mul_lt_mul_left pos).mp le,rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left hj pos,dvd_mul_right _ _⟩
  rw [e,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pos h),
    Finset.card_range]

theorem skew_period (hx : IsSkewPrimitiveElem k g.val 1 x)
    (nt : x ∉ Submodule.span k {g.val - 1}) {r : ℕ}
    (d : exponent k H ∣ orderOf g * r) : (r:k) = 0 := by
  have e := select_blocks k H g hx r
  rw [(test k H _).mp d,power_zero,hx.counit_eq_zero,zero_smul,map_zero] at e
  refine (smul_eq_zero.mp e.symm).resolve_right fun h => nt ?_
  exact (mem_groupLikeSpan_iff g 1 ⟨x,hx⟩).mp ((Submodule.Quotient.mk_eq_zero _).mp h)

/-- A nontrivial skew primitive forces the extra characteristic factor
in positive characteristic and infinite exponent in characteristic zero. -/
theorem skew_dvd (hx : IsSkewPrimitiveElem k g.val 1 x)
    (nt : x ∉ Submodule.span k {g.val - 1}) :
    orderOf g * ringChar k ∣ exponent k H := by
  obtain ⟨r,hr⟩ := groupLike_dvd k H g
  rw [hr]
  exact Nat.mul_dvd_mul_left _ ((CharP.cast_eq_zero_iff k (ringChar k) r).mp (skew_period k H g hx nt hr.dvd))

theorem nontrivial_skew (h : G) (hx : IsSkewPrimitiveElem k g.val h.val x)
    (nt : x ∉ Submodule.span k {g.val - h.val}) :
    orderOf (g*h⁻¹) * ringChar k ∣ exponent k H := by
  have hy : IsSkewPrimitiveElem k (g*h⁻¹).val 1 (x*(h⁻¹).val) := by
    constructor
    · rw [Bialgebra.counit_mul,hx.counit_eq_zero,zero_mul]
    rw [Bialgebra.comul_mul,hx.comul_eq_tmul_add_tmul,
      (h⁻¹).isGroupLikeElem_val.comul_eq_tmul_self,add_mul,
      Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      ← GroupLike.val_mul h,mul_inv_cancel,GroupLike.val_one,GroupLike.val_mul]
  refine skew_dvd k H _ hy fun he => nt ?_
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  have e := congrArg (· * h.val) hc
  rwa [smul_mul_assoc,sub_mul,← GroupLike.val_mul,mul_assoc,inv_mul_cancel,mul_one,
    one_mul,mul_assoc,← GroupLike.val_mul,inv_mul_cancel,GroupLike.val_one,mul_one] at e

variable [CharZero k]

/-- Example 2.4 over any characteristic-zero field and for either endpoint. -/
theorem skew_infinite (h : G) (hx : IsSkewPrimitiveElem k g.val h.val x)
    (nt : x ∉ Submodule.span k {g.val - h.val}) : exponent k H = 0 := by
  simpa using nontrivial_skew k H g h hx nt

theorem pointed_infinite (pt : IsPointedCoalgebra k H) (ns : groupLikeSpan k H ≠ ⊤) :
    exponent k H = 0 := by
  have h : ¬ IsCosemisimpleCoalgebra k H := by
    intro hc
    apply ns
    rw [groupLikeSpan,← pt.coradical_zero_eq_span]
    exact coalgebraCoradical_zero_eq_top k H ((cosemisimple_iff_coradical_eq k H).mp hc)
  obtain ⟨a,b,x,hx,nt⟩ := exists_nontrivial_skewPrimitive pt h
  exact skew_infinite k H a b hx nt

/-- The obstruction in the paper is stated using the subalgebra generated by g. -/
theorem outside_cyclic (hx : IsSkewPrimitiveElem k g.val 1 x)
    (nt : x ∉ Algebra.adjoin k {g.val}) : exponent k H = 0 := by
  apply skew_infinite k H g 1 hx
  intro e
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp e
  exact nt ((Algebra.adjoin k {g.val}).smul_mem
    (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) (Subalgebra.one_mem _)) c)

end CatLib.HopfExponent
