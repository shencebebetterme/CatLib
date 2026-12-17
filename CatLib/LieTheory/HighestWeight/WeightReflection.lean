/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:13:15 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.FiniteIntegrable
public import CatLib.LieTheory.HighestWeight.IntegralSlTwoWeights
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Opposite weight spaces and Weyl symmetry -/

@[expose] public section
namespace CatLib.LieTheory

open LieModule LieAlgebra Module

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    {h e f : L} (t : IsSl2Triple h e f)

omit [CharZero K] in
private theorem weight_shift {z y : L} {a c : K} (hy : ⁅z,y⁆ = a • y)
    {v : V} (hv : ⁅z,v⁆ = c • v) (n : ℕ) :
    ⁅z,(toEnd K L V y ^ n) v⁆ = (c + n*a) • (toEnd K L V y ^ n) v := by
  induction n with
  | zero => simp [hv]
  | succ n ih =>
    rw [pow_succ', End.mul_apply, toEnd_apply_apply, leibniz_lie, hy, smul_lie,
      ih, lie_smul, ← add_smul]
    congr 1
    push_cast
    ring

local notation "F" => toEnd K L V f
include t in
omit [CharZero K] in
private theorem raise_bound {v : V} {c : K} (hv : ⁅h,v⁆ = c • v)
    {d : ℕ} (hd : (F ^ d) v = 0) : (F ^ (d+1)) ⁅e,v⁆ = 0 := by
  induction d generalizing v c with
  | zero =>
    have he : v = 0 := by simpa using hd
    simp [he]
  | succ d ih =>
    rw [pow_succ, End.mul_apply, toEnd_apply_apply] at hd
    have hw : ⁅h,⁅f,v⁆⁆ = (c-2) • ⁅f,v⁆ := by
      rw [leibniz_lie, t.lie_lie_smul_f K, neg_lie, smul_lie, hv, lie_smul, sub_smul,
        sub_eq_neg_add]
    have h0 : (F ^ (d+1)) v = 0 := by rw [pow_succ, End.mul_apply]; exact hd
    rw [pow_succ, End.mul_apply, toEnd_apply_apply, leibniz_lie, ← lie_skew f e,
      t.lie_e_f, neg_lie, hv, map_add, map_neg, map_smul, h0, ih hw hd, smul_zero, neg_zero,
      zero_add]

variable [FiniteDimensional K V]

include t in
/-- Lowering n times is injective on the n-eigenspace. A vector killed
early would raise to another such vector until a primitive vector is reached. -/
theorem lowering_injective_weight {v : V} {n : ℕ} (hv : ⁅h,v⁆ = (n : K) • v)
    (h0 : (F ^ n) v = 0) : v = 0 := by
  obtain ⟨d,hd⟩ := nilpotent_weight_operator (V := V) h e two_ne_zero (t.lie_h_e_smul K)
  have kill : (toEnd K L V e ^ d) v = 0 := by rw [hd]; rfl
  clear hd
  induction d generalizing v n with
  | zero => simpa using kill
  | succ d ih =>
    rw [pow_succ, End.mul_apply, toEnd_apply_apply] at kill
    have hw : ⁅h,⁅e,v⁆⁆ = ((n+2 : ℕ) : K) • ⁅e,v⁆ := by
      rw [leibniz_lie, t.lie_h_e_smul K, smul_lie, hv, lie_smul, ← add_smul, add_comm]
      push_cast
      rfl
    have he := ih hw (by rw [pow_succ', End.mul_apply, raise_bound t hv h0, map_zero]) kill
    by_contra hn
    have hp : t.HasPrimitiveVectorWith v (n : K) := ⟨hn,hv,he⟩
    exact hp.pow_toEnd_f_ne_zero_of_eq_nat rfl (le_refl n) h0

omit [CharZero K] in
private theorem le_dim {X Y : Submodule K V} {T : End K V}
    (h : Set.MapsTo T X Y) (hi : Set.InjOn T X) :
    finrank K X ≤ finrank K Y := by
  let g : X →ₗ[K] Y := (T.domRestrict X).codRestrict Y (fun u => h u.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := g)
    (fun u v he => Subtype.ext (hi u.property v.property (congrArg Subtype.val he)))

omit [CharZero K] in
private theorem bijOn_of_back {X Y : Submodule K V} {T U : End K V}
    (h : Set.MapsTo T X Y) (hi : Set.InjOn T X) (h' : Set.MapsTo U Y X)
    (hi' : Set.InjOn U Y) : Set.BijOn T X Y := by
  let g : X →ₗ[K] Y := (T.domRestrict X).codRestrict Y (fun u => h u.property)
  have hin : Function.Injective g :=
    fun u v he => Subtype.ext (hi u.property v.property (congrArg Subtype.val he))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (le_dim h hi) (le_dim h' hi'))).mp hin
  refine ⟨h,hi,fun v hv => ?_⟩
  obtain ⟨u,hu⟩ := hs ⟨v,hv⟩
  exact ⟨u,u.property,congrArg Subtype.val hu⟩

include t in
/-- The n-fold lowering map identifies the eigenspaces of eigenvalues
n and −n. The reflected triple gives the inverse-direction raising map. -/
theorem lowering_bijective_weight (n : ℕ) :
    Set.BijOn (F ^ n) ((toEnd K L V h).eigenspace (n : K))
      ((toEnd K L V h).eigenspace (-(n : K))) := by
  have aux {a b c : L} (T : IsSl2Triple a b c) :
      Set.MapsTo (toEnd K L V c ^ n) ((toEnd K L V a).eigenspace (n : K))
        ((toEnd K L V a).eigenspace (-(n : K))) ∧
      Set.InjOn (toEnd K L V c ^ n) ((toEnd K L V a).eigenspace (n : K)) := by
    constructor
    · intro v hv
      apply End.mem_eigenspace_iff.mpr
      have hh : ⁅a,c⁆ = (-(2:K)) • c := by rw [neg_smul, T.lie_lie_smul_f K]
      have h' := weight_shift hh (v := v) (c := (n:K)) (End.mem_eigenspace_iff.mp hv) n
      rw [show (n : K)+n*(-2) = -n by ring] at h'
      exact h'
    · intro u hu v hv he
      apply sub_eq_zero.mp
      apply lowering_injective_weight (K := K) T (n := n)
      · exact End.mem_eigenspace_iff.mp (Submodule.sub_mem _ hu hv)
      · rw [map_sub, he, sub_self]
  obtain ⟨hm,hi⟩ := aux t
  have opp := aux t.symm
  have neg (a : K) : (toEnd K L V (-h)).eigenspace a = (toEnd K L V h).eigenspace (-a) := by
    ext v
    rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, map_neg, LinearMap.neg_apply, neg_smul]
    exact neg_eq_iff_eq_neg
  rw [neg, neg, neg_neg] at opp
  exact bijOn_of_back hm hi opp.1 opp.2

variable [IsAlgClosed K] [FiniteDimensional K L] [IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
local notation "Q" => IsKilling.rootSystem H
local notation "D" => Module.Dual K H

omit [IsAlgClosed K] [FiniteDimensional K L] [IsKilling K L] [H.IsCartanSubalgebra] in
private theorem shift_injection {h : H} {e f : L} (t : IsSl2Triple (h : L) e f)
    (μ ν : D) {r : H → K} (hf : ∀ z : H, ⁅(z : L),f⁆ = r z • f)
    {n : ℕ} (hn : μ h = (n : K)) (eq : ∀ z, ν z = μ z + n * r z) :
    finrank K (weightSpace V (μ : H → K)) ≤ finrank K (weightSpace V (ν : H → K)) := by
  let X := (weightSpace V (μ : H → K)).toSubmodule
  let Y := (weightSpace V (ν : H → K)).toSubmodule
  apply le_dim (X := X) (Y := Y) (T := toEnd K L V f ^ n)
  · intro v hv
    apply (mem_weightSpace _ _).mpr
    intro z
    rw [eq]
    exact weight_shift (hf z) (v := v) ((mem_weightSpace _ _).mp hv z) n
  · intro u hu v hv he
    apply sub_eq_zero.mp
    apply lowering_injective_weight (K := K) t (n := n)
    · have hmem : u - v ∈ weightSpace V (μ : H → K) := X.sub_mem hu hv
      rw [← hn]
      exact (mem_weightSpace _ _).mp hmem h
    · rw [map_sub, he, sub_self]

variable (V) in
private theorem reflection_le (α : H.root) (μ : D) :
    finrank K (weightSpace V (μ : H → K)) ≤
      finrank K (weightSpace V ((Q).reflection α μ : H → K)) := by
  classical
  by_cases hz : Subsingleton (weightSpace V (μ : H → K))
  · rw [finrank_zero_of_subsingleton]; exact Nat.zero_le _
  have : Nontrivial (weightSpace V (μ : H → K)) := not_subsingleton_iff_nontrivial.mp hz
  obtain ⟨v,hv0⟩ := exists_ne (0 : weightSpace V (μ : H → K))
  have hne : (v : V) ≠ 0 := fun he => hv0 (Subtype.ext he)
  have hv : (v : V) ∈ weightSpace V (μ : H → K) := v.property
  have ha := H.isNonZero_coe_root α
  obtain ⟨h,e,f,t,he,hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero ha
  obtain rfl := t.h_eq_coroot ha he hf
  obtain ⟨k,hk⟩ := ordinaryWeight_coroot_integral H ha hne hv
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg k
  · rw [Int.cast_natCast] at hk
    apply shift_injection H t μ _ (fun z => IsKilling.lie_eq_smul_of_mem_rootSpace hf z) hk.symm
    intro z
    rw [RootPairing.reflection_apply]
    change μ z - μ (IsKilling.coroot α.val) * α.val z = μ z + (n:K) * -α.val z
    rw [← hk, mul_neg, sub_eq_add_neg]
  · rw [Int.cast_neg, Int.cast_natCast] at hk
    apply shift_injection H (h := -IsKilling.coroot α.val) t.symm μ _
      (fun z => IsKilling.lie_eq_smul_of_mem_rootSpace he z) (n := n) (by rw [map_neg, ← hk, neg_neg])
    intro z
    rw [RootPairing.reflection_apply]
    change μ z - μ (IsKilling.coroot α.val) * α.val z = μ z + (n:K) * α.val z
    rw [← hk, neg_mul, sub_neg_eq_add]

variable (V) in
/-- The full Cartan weight multiplicity is invariant under every Weyl element.
The proof uses root-string injections in each direction, including for singular
weights and for weights with zero multiplicity. -/
theorem weyl_weight_multiplicity (w : (Q).weylGroup) (μ : D) :
    finrank K (weightSpace V (w.val.weightEquiv μ : H → K)) =
      finrank K (weightSpace V (μ : H → K)) := by
  refine RootPairing.weylGroup.induction Q (pred := fun g _ => ∀ x : D,
    finrank K (weightSpace V (g.weightEquiv x : H → K)) =
      finrank K (weightSpace V (x : H → K))) ?_ ?_ ?_ w.property μ
  · intro α x
    apply le_antisymm _ (reflection_le V H α x)
    have step := reflection_le V H α ((Q).reflection α x)
    exact step.trans_eq (congrArg (fun u : D => finrank K (weightSpace V (u : H → K)))
      ((Q).reflection_same α x))
  · intro x; rfl
  · exact fun a b _ _ ha hb x => (ha (b.weightEquiv x)).trans (hb x)


end CatLib.LieTheory
