/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:39:50 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Gauss
public import Mathlib.GroupTheory.IndexNSmul

/-! # The index of the type B level lattice in odd rank -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "L" => Fin n → ℤ
local notation "G" => LevelGroup (T) (K)
local notation "U" => spinNode hn


def spinSum (n : ℕ) : (Fin n → ℤ) →+ ZMod 4 where
  toFun x := ((∑ j, doubled j x : ℤ) : ZMod 4)
  map_zero' := by simp
  map_add' := by simp [sum_add_distrib]

theorem doubled_spin (i : Fin n) :
    doubled i (Pi.single (U) 1) = 1 := by
  have hu := spinNode_last hn
  simp [doubled,Pi.single_apply,show i ≤ (U) by omega,show n ≤ (U).val+1 by omega]

include hn in
theorem spin_onto (o : Odd n) : Function.Surjective (spinSum n) := by
  have p : IsUnit (n : ZMod 4) :=
    (ZMod.isUnit_iff_coprime n 4).mpr ((Nat.coprime_two_right.mpr o).pow_right 2)
  intro y
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (y * (n : ZMod 4)⁻¹)
  refine ⟨a • Pi.single (U) 1,?_⟩
  rw [map_zsmul,zsmul_eq_mul,ha,mul_assoc]
  have e : spinSum n (Pi.single (U) 1) = n := by
    simp [spinSum,doubled_spin hn]
  rw [e,ZMod.inv_mul_of_unit _ p,mul_one]

theorem sum_even (o : Odd n) {x : L} (h : 4 ∣ ∑ i, doubled i x) (i : Fin n) :
    2 ∣ doubled i x := by
  have u : (↑(∑ j, doubled j x) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_trans (by decide : (2:ℤ) ∣ 4) h)
  rw [Int.cast_sum] at u
  simp only [fun j => doubled_mod_two x j i,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  exact (ZMod.isUnit_iff_coprime n 2 |>.mpr (Nat.coprime_two_right.mpr o)).mul_right_eq_zero.mp u

include hn in
theorem spin_criterion (o : Odd n) (x : L) :
    x ∈ (spinSum n).ker ↔ ∀ y, 4 ∣ dot x y := by
  rw [AddMonoidHom.mem_ker]
  change ((∑ i, doubled i x : ℤ) : ZMod 4) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  change 4 ∣ ∑ i, doubled i x ↔ _
  constructor
  · intro h y
    have e : 4 ∣ dot x y - (∑ i, doubled i x) * doubled (U) y := by
      rw [dot,sum_mul,← sum_sub_distrib]
      apply Finset.dvd_sum
      intro i _
      rw [← mul_sub]
      have v : 2 ∣ doubled i y - doubled (U) y :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,doubled_mod_two y i (U),sub_self])
      exact mul_dvd_mul (sum_even o h i) v
    exact (dvd_sub_left (dvd_mul_of_dvd_left h _)).mp e
  intro h
  simpa [dot,doubled_spin hn] using h (Pi.single (U) 1)

def weightMap : (Fin n → ℤ) ≃+ (T).levelForm.lattice where
  toEquiv := (T).dynkinCoordinates.symm
  map_add' := (T).lattice_add

def pointMap : (Fin n → ℤ) →+ G :=
  (Submodule.mkQ _).toAddMonoidHom.comp (weightMap hn).toAddMonoidHom

local notation "F" => DynkinType.levelForm (T)

theorem integral_iff (o : Odd n) (x : L) :
    ((weightMap hn x).val ∈ (F).form.dualSubmodule (F).lattice) ↔ x ∈ (spinSum n).ker := by
  have e (y : L) : (F).form (weightMap hn x) (weightMap hn y) ∈ (1 : Submodule ℤ ℝ) ↔
      4 ∣ dot x y := by
    rw [Submodule.mem_one]
    change (∃ a : ℤ, (a : ℝ) = pair hn x y) ↔ _
    constructor
    · rintro ⟨a,h⟩
      refine ⟨a,Int.cast_injective (α:=ℝ) ?_⟩
      rw [← four_pair hn,Int.cast_mul,Int.cast_ofNat,h]
    rintro ⟨a,h⟩
    have u := four_pair hn x y
    rw [h,Int.cast_mul,Int.cast_ofNat] at u
    exact ⟨a,by linarith⟩
  rw [spin_criterion hn o]
  constructor
  · exact fun h y => (e y).mp (h _ (weightMap hn y).property)
  intro h v hv
  obtain ⟨y,hy⟩ := (weightMap hn).surjective ⟨v,hv⟩
  have t := (e y).mpr (h y)
  rwa [hy] at t

theorem point_kernel (o : Odd n) : (pointMap hn).ker =
    (spinSum n).ker.map (nsmulAddMonoidHom (4*n)) := by
  have nz : ((4*n:ℕ) : ℝ) ≠ 0 := by positivity
  ext x
  rw [AddMonoidHom.mem_ker]
  change (Submodule.Quotient.mk (weightMap hn x) : G) = Submodule.Quotient.mk 0 ↔ _
  rw [Submodule.Quotient.eq,sub_zero]
  change ((↑((T).shiftedLevel (K)) : ℝ)⁻¹ • (weightMap hn x).val ∈
    (F).form.dualSubmodule (F).lattice) ↔ _
  rw [odd_shift]
  constructor
  · intro h
    have v : ((↑(4*n:ℕ) : ℝ)⁻¹ • (weightMap hn x).val) ∈ (F).lattice :=
      fun y hy => h _ ((F).integral hy)
    obtain ⟨y,hy⟩ := (weightMap hn).surjective ⟨_,v⟩
    refine ⟨y,(integral_iff hn o y).mp (by rwa [hy]),?_⟩
    apply (weightMap hn).injective
    change weightMap hn ((4*n) • y) = _
    apply Subtype.ext
    rw [map_nsmul,hy,Submodule.coe_smul_of_tower]
    exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm.trans (smul_inv_smul₀ nz _)
  rintro ⟨y,h,rfl⟩
  change ((↑(4*n:ℕ) : ℝ)⁻¹ • (weightMap hn ((4*n) • y)).val ∈ _)
  rw [map_nsmul,Submodule.coe_smul_of_tower,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ nz]
  exact (integral_iff hn o y).mpr h

theorem index_surj {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (h : Function.Surjective f) : f.ker.index = Nat.card B := by
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr h]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv

theorem group_order (o : Odd n) : Nat.card (G) = 4*(4*n)^n := by
  have s : Function.Surjective (pointMap hn) := by
    intro u
    induction u using Submodule.Quotient.induction_on with | _ v =>
    obtain ⟨x,rfl⟩ := (weightMap hn).surjective v
    exact ⟨x,rfl⟩
  have inj : Function.Injective (nsmulAddMonoidHom (α:=L) (4*n)) := by
    intro x y e
    ext i
    have eq := congrFun e i
    change ((4*n) • x) i = ((4*n) • y) i at eq
    rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at eq
    exact mul_left_cancel₀ (by positivity) eq
  rw [← index_surj _ s,point_kernel hn o,AddSubgroup.index_map_of_injective _ inj,
    index_surj _ (spin_onto hn o),AddSubgroup.index_range_nsmul,Nat.card_eq_fintype_card,
    ZMod.card,Module.finrank_pi,Fintype.card_fin]

end CatLib.WZW.TypeB
