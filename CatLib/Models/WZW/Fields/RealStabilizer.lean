/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:10:26 +08:00
-/
module

public import CatLib.Models.WZW.Fields.QuantumInteger
public import CatLib.Models.WZW.Fields.Stabilizer
public import CatLib.Models.WZW.Fields.Inversion

/-! # Recovering real cyclotomic subfields from residue tests -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k
open SlTwo (realField)

theorem fixes_real_iff {m n e : ℕ} (hm : 1 < m) (hn : 0 < n) (dvd : m ∣ n)
    (σ : ℂ ≃+* ℂ) (g : σ (zeta n) = zeta n ^ e) :
    FixesField (realField m) σ ↔ e%m = 1 ∨ e%m+1 = m := by
  obtain ⟨b,rfl⟩ := dvd
  rw [mul_comm] at g
  have z := zeta_multiple b m (Nat.pos_of_mul_pos_left hn)
  have p : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp _ (by omega)
  have eq : σ (zeta m) = zeta m ^ (e%m) := by
    rw [← pow_eq_pow_mod e p.pow_eq_one,← z,map_pow,g,← pow_mul,mul_comm e,pow_mul]
  have inv : zeta m ^ (m-1) = (zeta m)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel hm.le]
    exact p.pow_eq_one
  constructor
  · intro h
    have r := zeta_alternatives σ h
    rw [eq,← inv] at r
    rcases r with r|r
    · exact Or.inl (p.pow_inj (Nat.mod_lt _ (by omega)) hm (r.trans (pow_one _).symm))
    have := p.pow_inj (Nat.mod_lt _ (by omega)) (by omega : m-1 < m) r
    omega
  intro h
  change realField m ≤ fixedBy σ
  refine adjoin_simple_le_iff.mpr ?_
  change σ _ = _
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  have x := congrArg σ (zeta_add_inv m)
  rw [map_add,map_inv₀,map_mul,map_ofNat,eq] at x
  rw [← x,← zeta_add_inv]
  rcases h with h|h
  · rw [h,pow_one]
  rw [show e%m = m-1 by omega,inv,inv_inv,add_comm]

theorem fixes_sup {K T : IntermediateField ℚ ℂ} (σ : ℂ ≃+* ℂ) :
    FixesField (K ⊔ T) σ ↔ FixesField K σ ∧ FixesField T σ :=
  show K ⊔ T ≤ fixedBy σ ↔ _ from sup_le_iff

theorem galois_inclusion {K T : IntermediateField ℚ ℂ} (hK : K ≤ algebraicClosure ℚ ℂ)
    (hT : T ≤ algebraicClosure ℚ ℂ) (h : ∀ σ, FixesField T σ → FixesField K σ) :
    K ≤ T := fun _ hx => mem_of_fixed_complex T hT (hK hx) (fun σ f => h σ f _ hx)

theorem real_algebraic {m : ℕ} (h : 0 < m) : realField m ≤ algebraicClosure ℚ ℂ :=
  (real_le_cyclotomic m).trans (adjoin_simple_le_iff.mpr (zeta_algebraic h))

theorem fixes_signed {m e : ℕ} (hm : 1 < m) {K : IntermediateField ℚ ℂ}
    (le : K ≤ realField m) (fix : ∀ σ : ℂ ≃+* ℂ, σ (zeta m) = zeta m ^ e → FixesField K σ)
    (σ : ℂ ≃+* ℂ) {a : Fin m} (g : σ (zeta m) = zeta m ^ a.val)
    (p : a.val = 1 ∨ a.val + 1 = m ∨ a.val = e ∨ a.val + e = m) :
    FixesField K σ := by
  rcases p with p|p
  · have h := (fixes_real_iff hm (by omega) (dvd_refl _) σ g).mpr
      (Or.inl (by rw [Nat.mod_eq_of_lt a.isLt,p]))
    exact fun _ hx => h _ (le hx)
  rcases p with p|p|p
  · have h := (fixes_real_iff hm (by omega) (dvd_refl _) σ g).mpr
      (Or.inr (by rw [Nat.mod_eq_of_lt a.isLt]; exact p))
    exact fun _ hx => h _ (le hx)
  · exact fix σ (by rw [g,p])
  let τ : ℂ ≃+* ℂ := starRingAut
  have prim : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp _ (by omega)
  have y : τ (zeta m) = zeta m ^ (m-1) := by
    change (starRingEnd ℂ) _ = _
    rw [zeta_conjugate]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel hm.le]
    exact prim.pow_eq_one
  have hy := (fixes_real_iff hm (by omega) (dvd_refl _) τ y).mpr (Or.inr
    (by rw [Nat.mod_eq_of_lt (by omega : m-1 < m)]; omega))
  have f := fix (τ.trans σ) (by
    change σ ((starRingEnd ℂ) _) = _
    rw [zeta_conjugate,map_inv₀,g]
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_add,p]
    exact prim.pow_eq_one)
  intro x hx
  have eq := f x hx
  change σ (τ x) = x at eq
  rwa [hy x (le hx)] at eq

end CatLib.WZW
