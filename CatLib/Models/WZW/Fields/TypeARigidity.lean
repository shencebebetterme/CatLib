/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:02:36 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeAPermutation

/-! # The isolated letter of the first fundamental column in type A -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Fin (n+1)
local notation "V" => exterior hn hk 1
variable (σ : ℂ ≃+* ℂ) (fix : ∀ x ∈ eigenvalueField (A n hn) k, σ x = x)

include fix in
theorem fix_v (hn' : 2 ≤ n) (hk' : 3 ≤ k) : σ (v hn k) = v hn k := by
  let h : 1 ≤ k := by omega
  let a := exterior hn h 1
  have e : κ = k+(n+1) := by rw [shiftedLevel,dualCoxeter_A]
  have alt : σ (v hn k) = v hn k ∨ σ (v hn k) = (v hn k)⁻¹ := by
    let := SimpleClass.fintype ℂ (W (T) k)
    have le := ((fusionBasedRingData (C := W (T) k) ℂ).globalFPField_le.trans
      (field_bounds (t := T) (k := k)).2.2)
    rw [(dimension_fields hn h).1,ite_eq_right (by omega : k ≠ 1)] at le
    exact zeta_alternatives σ (fun x hx => fix x (le hx))
  refine alt.resolve_right fun inv => ?_
  obtain ⟨p,hp⟩ := permute_letters hn h σ fix a
  have pref (j : J) : prefixSum a.val j = if j.val = 0 then 0 else j.val+1 := vector_prefix hn h j
  have rev (i j : J) (d : ℕ) (hd : d ≤ 2)
      (eq : prefixSum a.val j = prefixSum a.val i + d) :
      prefixSum a.val (p i) = prefixSum a.val (p j) + d := by
    have l := (letter_distance hn a i j d (by rw [pref]; split <;> omega)).mpr eq
    have g := congrArg σ l
    rw [hp,map_mul,map_pow,inv,inv_pow,hp] at g
    exact (letter_distance hn a (p j) (p i) d (by rw [pref]; split <;> omega)).mp
      ((inv_mul_eq_iff_eq_mul₀ (pow_ne_zero d (show v hn k ≠ 0 from Complex.exp_ne_zero _))).mp g.symm)
  have adj (i : Fin n) (hi : 0 < i.val) :
      (p i.castSucc).val ≠ 0 ∧ (p i.succ).val ≠ 0 := by
    have t := rev i.castSucc i.succ 1 (by decide) (by
      simp only [pref,Fin.val_succ,Fin.val_castSucc]; split_ifs <;> omega)
    rw [pref,pref] at t
    split_ifs at t <;> omega
  obtain ⟨j,hj⟩ := p.surjective 0
  have j0 : j.val = 0 := by
    have val : (p j).val = 0 := congrArg Fin.val hj
    by_contra ne
    by_cases t : j.val < n
    · exact (adj ⟨j.val,t⟩ (by simp; omega)).1 val
    · let i : Fin n := ⟨n-1,by omega⟩
      have ij : i.succ = j := Fin.ext (by simp [i]; omega)
      exact (adj i (by simp [i]; omega)).2 (ij.symm ▸ val)
  have t := rev j ⟨1,by omega⟩ 2 le_rfl (by simp [pref,j0])
  rw [hj,pref] at t
  simp at t

end CatLib.WZW.TypeA
