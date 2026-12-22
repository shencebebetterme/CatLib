/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:10:00 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Cyclotomic
public import CatLib.Models.WZW.Fields.Characters

/-! # Passing from a cyclotomic bound to its real subfield -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Real
open SlTwo (realField)

theorem zeta_add_inv (m : ℕ) :
    zeta m + (zeta m)⁻¹ = 2 * (cos (2*π/m) : ℂ) := by
  rw [Complex.ofReal_cos,Complex.cos,zeta,← Complex.exp_neg]
  push_cast
  rw [show 2*(π : ℂ)/m*Complex.I = 2*π*Complex.I/m by ring]
  ring

theorem real_le_cyclotomic (m : ℕ) : realField m ≤ cyclotomic m := by
  apply adjoin_simple_le_iff.mpr
  have h : zeta m ∈ cyclotomic m := mem_adjoin_simple_self ℚ _
  have e := (cyclotomic m).div_mem ((cyclotomic m).add_mem h ((cyclotomic m).inv_mem h))
    (show (2 : ℂ) ∈ cyclotomic m by norm_num)
  rwa [zeta_add_inv,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at e

theorem cyclotomic_agree {m : ℕ} (σ τ : ℂ ≃+* ℂ) (e : σ (zeta m) = τ (zeta m))
    {x : ℂ} (hx : x ∈ cyclotomic m) : σ x = τ x := by
  unfold cyclotomic at hx
  induction hx using adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact e
  | algebraMap y => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | inv x _ hx => rw [map_inv₀,map_inv₀,hx]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]

theorem real_mem {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ cyclotomic m) (hr : conj z = z) :
    z ∈ realField m := by
  have le : cyclotomic m ≤ algebraicClosure ℚ ℂ :=
    adjoin_simple_le_iff.mpr (zeta_algebraic hm)
  refine mem_of_fixed_complex _ ((real_le_cyclotomic m).trans le) (le hz) ?_
  intro σ h
  rcases zeta_alternatives σ h with e|e
  · exact cyclotomic_agree σ (RingEquiv.refl _) e hz
  · refine (cyclotomic_agree σ (starRingAut : ℂ ≃+* ℂ) ?_ hz).trans hr
    rw [e]
    change _ = conj (zeta m)
    rw [zeta, ← Complex.exp_neg, ← Complex.exp_conj]
    simp [map_ofNat,neg_div]

theorem real_upper {m : ℕ} (hm : 0 < m) {t : DynkinType} {k : ℕ}
    (h : eigenvalueField t k ≤ cyclotomic m) (dual : ∀ a : Weight t k, t.charge k a = a) :
    eigenvalueField t k ≤ realField m := by
  have hr := (verlindeField_real_iff _ (quantumModel t k).modular.modular).mpr (by
    intro i
    obtain ⟨a,rfl⟩ := (quantumModel t k).labels.surjective i
    rw [← quantumModel_labels_charge,dual])
  exact fun _ hz => real_mem hm (h hz) (hr _ hz)

end CatLib.WZW
