/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:12:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ToralFaithful

/-! # Every restricted weight defines a character on the torus -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Coalgebra Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {l : ℕ}
    {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {D : Datum k ι} (π : U D →ₐc[k] H) (surj : Function.Surjective π)
    (hq : IsPrimitiveRoot D.q l) (hd : ∀ i, (D.d i).Coprime l)
    (det : l.Coprime D.A.det.natAbs)
local notation "Γ" => GroupLike k H
include surj hq hd det

theorem toral_character (survive : ∀ i, π (E D i) ≠ 0)
    (w : ι → kˣ) (period : ∀ i, w i ^ l = 1) :
    ∃ χ : (Γ) →* kˣ, ∀ i, χ (toral π i) = w i := by
  let : CommGroup (Γ) := ⟨toral_abelian π surj⟩
  let P (g : Γ) (v : ι → ℤ) := ∀ j,
    g.val * π (E D j) = ((D.param j ^ ((D.A *ᵥ v) j) : kˣ) : k) • (π (E D j) * g.val)
  choose v hv using fun g : Γ => (show ∃ v, P g v from
    (toral_word π surj g).imp (fun _ h => h.2))
  let f (g : Γ) := ∏ i, w i ^ v g i
  have eval (g : Γ) (t : ι → ℤ) (ht : P g t) : f g = ∏ i, w i ^ t i := by
    have dvd : ∀ i, (l:ℤ) ∣ (v g - t) i := by
      apply toral_separation hq hd det
      intro i
      have nz : π (E D i) * g.val ≠ 0 := by
        intro z
        apply survive i
        have h := congrArg (· * (g⁻¹).val) z
        rwa [mul_assoc,← GroupLike.val_mul,mul_inv_cancel,GroupLike.val_one,mul_one,zero_mul] at h
      have e := smul_left_injective k nz ((hv g i).symm.trans (ht i))
      rw [mulVec_sub,Pi.sub_apply,_root_.zpow_sub,mul_inv_eq_one.mpr (Units.ext e)]
      rfl
    refine Finset.prod_congr rfl fun i _ => ?_
    apply mul_inv_eq_one.mp
    rw [← _root_.zpow_sub,← Pi.sub_apply]
    obtain ⟨a,ha⟩ := dvd i
    rw [ha,_root_.zpow_mul,zpow_natCast,period,_root_.one_zpow]
  have one : f 1 = 1 := by rw [eval 1 0 (by intro i; simp)]; simp
  have mul (a b : Γ) : f (a*b)=f a*f b := by
    have e : P (a*b) (v a+v b) := by
      intro i
      rw [GroupLike.val_mul,mul_assoc,hv b,mul_smul_comm,← mul_assoc,hv a,
        smul_mul_assoc,smul_smul,mul_assoc,mulVec_add,Pi.add_apply,_root_.zpow_add,Units.val_mul,
        mul_comm ((D.param i ^ ((D.A *ᵥ v b) i) : kˣ) : k)]
    rw [eval _ _ e]
    simp only [Pi.add_apply,_root_.zpow_add,Finset.prod_mul_distrib,f]
  refine ⟨⟨⟨f,one⟩,mul⟩,fun i => ?_⟩
  change f (toral π i) = w i
  rw [eval _ (Pi.single i 1)]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ h; simp [Pi.single_eq_of_ne h]
    simp
  intro j
  rw [mulVec_single_one]
  change π (K D i) * π (E D j) = D.w j i • (π (E D j) * π (K D i))
  rw [← map_mul,K_mul_E,map_smul,map_mul,D.w_symm]

end CatLib.QuantumGroup
