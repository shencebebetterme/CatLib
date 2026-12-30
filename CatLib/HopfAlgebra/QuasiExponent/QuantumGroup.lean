/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:40:52 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Skew
public import CatLib.HopfAlgebra.QuasiExponent.Naturality
public import CatLib.HopfAlgebra.Quantum.Antipode

/-! # Quasi-exponents of finite Drinfeld–Jimbo quotients -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Coalgebra QuasiExponent SkewGeneration
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {ι : Type*} {D : Datum k ι} (π : U D →ₐc[k] H)

def toral (i : ι) : GroupLike k H :=
  ⟨π (K D i),(isGroupLike_K D i).map π⟩

omit [FiniteDimensional k H] in
theorem toral_commute (i j : ι) : Commute (toral π i) (toral π j) := by
  apply GroupLike.val_injective
  change π (K D i) * π (K D j) = π (K D j) * π (K D i)
  rw [← map_mul,← map_mul,torus D i j]

local notation "G" => Submonoid.closure (Set.range (toral π))

omit [FiniteDimensional k H] in
theorem toral_mem (i : ι) : toral π i ∈ G :=
  Submonoid.subset_closure ⟨i,rfl⟩

theorem toral_inverse (i : ι) : ∃ g ∈ G, g.val = π (Kinv D i) := by
  let n := Module.finrank k H
  have hn : 0 < n := dimension_pos k H
  have e := orderOf_dvd_iff_pow_eq_one.mp (orderOf_groupLike_dvd_finrank k H (toral π i))
  refine ⟨toral π i ^ (n-1),pow_mem (toral_mem π i) _,?_⟩
  have a : (toral π i ^ (n-1)).val * π (K D i) = 1 := by
    change (toral π i ^ (n-1) * toral π i).val = 1
    rw [← pow_succ,Nat.sub_add_cancel hn,e,GroupLike.val_one]
  rw [← one_mul (π (Kinv D i)),← a,mul_assoc,← map_mul,K_mul_Kinv,map_one,mul_one]

variable (surj : Function.Surjective π)
include surj

theorem skew_generated : generated (G) = ⊤ := by
  have h : ⊤ ≤ (generated (G)).comap π.toAlgHom := by
    rw [← adjoin_range_gen D]
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    change π (gen D a) ∈ generated (G)
    cases a with
    | K i => exact ⟨0,Degree.torus (toral π i) (toral_mem π i)⟩
    | Kinv i =>
      obtain ⟨g,hg,e⟩ := toral_inverse π i
      change π (Kinv D i) ∈ generated (G)
      rw [← e]
      exact ⟨0,Degree.torus g hg⟩
    | E i =>
      have e := (isSkewPrimitive_E D i).map π
      rw [map_one] at e
      exact ⟨1,Degree.skew 1 (toral π i) (G).one_mem (toral_mem π i) e⟩
    | F i =>
      obtain ⟨g,hg,eg⟩ := toral_inverse π i
      have e := (isSkewPrimitive_F D i).map π
      rw [map_one,← eg] at e
      exact ⟨1,Degree.skew g 1 hg (G).one_mem e⟩
  refine top_unique fun x _ => ?_
  obtain ⟨x,rfl⟩ := surj x
  exact h (show x ∈ (⊤ : Subalgebra k (U D)) from trivial)

theorem toral_generators (g : GroupLike k H) : g ∈ G :=
  SkewGeneration.groupLike_mem (skew_generated π surj) g

variable [CharZero k]

theorem qexp_iff (n : ℕ) : qexp k H ∣ n ↔ ∀ i, π (K D i) ^ n = 1 :=
  exponent_iff (toral π) (skew_generated π surj) (toral_commute π) n

theorem twist_order {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)
    {l : ℕ} (e : ∀ i, π (K D i)^l = 1) :
    letI := TwistedBy.hopfAlgebra hJ
    ∀ g : GroupLike k (TwistedBy J), orderOf g ∣ l := by
  let := TwistedBy.hopfAlgebra hJ
  intro g
  exact (Monoid.order_dvd_exponent g).trans ((twist_group_dvd hJ).trans
    ((qexp_iff π surj _).mpr e))

/-- Any Hopf subalgebra containing the torus has the same quasi-exponent.
In particular this applies to either Borel. -/
theorem toral_subalgebra {B : Type u} [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
    (j : B →ₐc[k] H) (hj : Function.Injective j) (ht : ∀ i, π (K D i) ∈ Set.range j) :
    qexp k B = qexp k H := by
  refine Nat.dvd_antisymm (QuasiExponent.subalgebra k j hj) ((qexp_iff π surj _).mpr ?_)
  intro i
  obtain ⟨x,hx⟩ := ht i
  have h : IsGroupLikeElem k (j x) := hx.symm ▸ (toral π i).isGroupLikeElem_val
  have a : IsGroupLikeElem k x := by
    have : Nontrivial B := Bialgebra.nontrivial k
    apply HopfExponent.groupLike_of_delta
    · intro e
      have t := h.counit_eq_one
      rw [e,map_zero,map_zero] at t
      exact zero_ne_one t
    · have inj : Function.Injective (TensorProduct.map j.toLinearMap j.toLinearMap) := by
        rw [← LinearMap.lTensor_comp_rTensor]
        exact (Module.Flat.lTensor_preserves_injective_linearMap _ hj).comp
          (Module.Flat.rTensor_preserves_injective_linearMap _ hj)
      apply inj
      rw [TensorProduct.map_tmul]
      exact (CoalgHomClass.map_comp_comul_apply j x).trans h.comul_eq_tmul_self
  rw [← hx,← map_pow]
  have e := congrArg GroupLike.val (orderOf_dvd_iff_pow_eq_one.mp (groupLike_order k B ⟨x,a⟩))
  rw [GroupLike.val_pow,GroupLike.val_one] at e
  exact (congrArg j e).trans (map_one _)

omit surj [CharZero k] [FiniteDimensional k H] in
theorem weight_period (i j : ι) {n : ℕ} (h : π (K D i)^n = 1)
    (he : π (E D j) ≠ 0) : D.w i j ^ n = 1 := by
  have e := congrArg π (K_mul_E D i j)
  rw [map_mul,map_smul,map_mul] at e
  have p (m : ℕ) : π (K D i)^m * π (E D j) =
      D.w i j ^ m • (π (E D j) * π (K D i)^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,mul_assoc,e,mul_smul_comm,← mul_assoc,ih,smul_mul_assoc,
        mul_assoc,smul_smul,← pow_succ' (D.w i j)]
  have t := p n
  rw [h,one_mul,mul_one] at t
  exact smul_left_injective k he (t.symm.trans (one_smul k _).symm)

theorem qexp_of_weight {l : ℕ} (h : ∀ i, π (K D i)^l = 1)
    (i j : ι) (hw : IsPrimitiveRoot (D.w i j) l) (he : π (E D j) ≠ 0) :
    qexp k H = l := by
  refine Nat.dvd_antisymm ((qexp_iff π surj _).mpr h) (hw.dvd_of_pow_eq_one _ ?_)
  exact weight_period π i j ((qexp_iff π surj _).mp dvd_rfl i) he

variable {l : ℕ} (powK : ∀ i, π (K D i)^l = 1) (odd : Odd l)

omit surj [CharZero k] [FiniteDimensional k H] in
theorem toral_of_zero_commutator (i : ι) (h : π (E D i) = 0 ∨ π (F D i) = 0)
    (hp : π (K D i)^l = 1) (ho : Odd l) : π (K D i) = 1 := by
  have e := congrArg π (commutator D i)
  simp only [map_sub,map_mul,map_smul] at e
  have t : D.coeff i • (π (K D i) - π (Kinv D i)) = 0 := by
    rcases h with h|h <;> simpa [h] using e.symm
  have z := sub_eq_zero.mp ((smul_eq_zero.mp t).resolve_left (D.coeff_ne_zero i))
  have a : π (K D i)^2 = 1 := by
    rw [sq,← map_one π,← K_mul_Kinv D i,map_mul,z]
  have w := pow_gcd_eq_one.mpr ⟨a,hp⟩
  rwa [(Nat.coprime_two_left.mpr ho).gcd_eq_one,pow_one] at w

section
variable {B : Type*} [Ring B] [HopfAlgebra k B] (ρ : U D →ₐc[k] B)

omit surj [CharZero k] in
theorem vanish_of_toral (i j : ι) (h : ρ (K D i) = 1) (hw : D.w i j ≠ 1) :
    ρ (E D j) = 0 ∧ ρ (F D j) = 0 := by
  have a := congrArg ρ (K_mul_E D i j)
  have b := congrArg ρ (K_mul_F D i j)
  simp only [map_mul,map_smul,h,one_mul,mul_one] at a b
  constructor
  · by_contra ne
    exact hw (smul_left_injective k ne (a.symm.trans (one_smul k _).symm))
  · by_contra ne
    exact (inv_ne_one.mpr hw) (smul_left_injective k ne (b.symm.trans (one_smul k _).symm))

omit surj [CharZero k] in
theorem trivial_of_toral (h : ∀ i, ρ (K D i) = 1) (hw : ∀ i, D.w i i ≠ 1) :
    ρ.toAlgHom = (Algebra.ofId k B).comp (Bialgebra.counitAlgHom k (U D)) := by
  apply hom_ext
  intro a
  change ρ (gen D a) = algebraMap k B (counit (R := k) (gen D a))
  rw [counit_gen]
  cases a with
  | E i => rw [epsilon,map_zero]; exact (vanish_of_toral ρ i i (h i) (hw i)).1
  | F i => rw [epsilon,map_zero]; exact (vanish_of_toral ρ i i (h i) (hw i)).2
  | K i => rw [epsilon,map_one]; exact h i
  | Kinv i =>
    rw [epsilon,map_one]
    change ρ (Kinv D i) = 1
    rw [← map_one ρ,← K_mul_Kinv D i,map_mul,h,one_mul]

end

omit surj [CharZero k] [FiniteDimensional k H] in
theorem diagonal_primitive (D : Datum k ι) (hq : IsPrimitiveRoot D.q l)
    (ho : Odd l) (i : ι) (hd : (D.d i).Coprime l) : IsPrimitiveRoot (D.w i i) l := by
  rw [Datum.w,D.diag,weight_eq,show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,zpow_natCast]
  exact (IsPrimitiveRoot.coe_units_iff.mpr (hq.pow_of_coprime _ hd)).pow_of_coprime _
    (Nat.coprime_two_left.mpr ho)

include powK odd in
/-- Every nontrivial finite-dimensional quotient with the specified torus
relations has quasi-exponent l. No PBW basis or root-vector relations are needed. -/
theorem qexp_root (hq : IsPrimitiveRoot D.q l) (hl : 1 < l)
    (hd : ∀ i, (D.d i).Coprime l) (nontriv : 1 < Module.finrank k H) :
    qexp k H = l := by
  have hw (i : ι) := diagonal_primitive D hq odd i (hd i)
  by_cases he : ∃ i, π (E D i) ≠ 0
  · obtain ⟨i,hi⟩ := he
    exact qexp_of_weight π surj powK i i (hw i) hi
  push Not at he
  have t := trivial_of_toral π (fun i =>
    toral_of_zero_commutator π i (.inl (he i)) (powK i) odd) (fun i => (hw i).ne_one hl)
  exfalso
  apply nontriv.not_ge
  refine finrank_le_one_iff.mpr ⟨1,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨counit (R := k) x,(Algebra.algebraMap_eq_smul_one _).symm.trans (AlgHom.congr_fun t x).symm⟩

end CatLib.QuantumGroup
