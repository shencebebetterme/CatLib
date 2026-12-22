/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:29:18 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE6Fields

/-! # The cubic cyclotomic Verlinde field at level one in type E₆ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₆.shiftedLevel k
local notation "X" => vector hk true
local notation "Q" => zeta (E₆.shiftedLevel k)

private theorem fixed (σ : ℂ ≃+* ℂ) (g : σ (zeta 39) = zeta 39 ^ 7) :
    FixesField (eigenvalueField E₆ 1) σ := by
  apply form.fixed (k := 1) σ (e := 7) g
  rintro ⟨u,hu⟩
  obtain ⟨x0,x1,x2,x3,x4,x5,rfl⟩ : ∃ x0 x1 x2 x3 x4 x5 : ℕ, u = ![x0,x1,x2,x3,x4,x5] := by
    refine ⟨u 0,u 1,u 2,u 3,u 4,u 5,?_⟩
    funext i
    change Fin 6 at i
    fin_cases i <;> rfl
  rw [level_eq] at hu
  change x0 + 2*x1 + 2*x2 + 3*x3 + 2*x4 + x5 ≤ 1 at hu
  have h : x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 ∧
      ((x0=0 ∧ x5=0) ∨ (x0=0 ∧ x5=1) ∨ (x0=1 ∧ x5=0)) := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨[1,3,2,0,4,3,1,2,3,5,4,3,1,2],by simp only [ScaledForm.column]; decide +kernel⟩
  · exact ⟨[2,0,3,1,2,3,4,3,1,2,0,3,2,5,4,3,1,2,0,3],by simp only [ScaledForm.column]; decide +kernel⟩
  · exact ⟨[4,3,1,2,0,3,2,4,5,4,3,1,2,0,3,2,4,3,1,5],by simp only [ScaledForm.column]; decide +kernel⟩

theorem level_one_verlinde : eigenvalueField E₆ 1 = cyclotomic 3 := by
  apply cyclotomic_three _ (nonselfdual_E₆ le_rfl)
  have le : eigenvalueField E₆ 1 ≤ cyclotomic 39 := upper
  have ha : cyclotomic 39 ≤ algebraicClosure ℚ ℂ :=
    adjoin_simple_le_iff.mpr (zeta_algebraic (by decide))
  intro x hx
  refine mem_of_fixed_complex _ (adjoin_simple_le_iff.mpr (zeta_algebraic (by decide))) (ha (le hx)) ?_
  intro σ fix
  obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 39) σ
  have f := fix _ (mem_adjoin_simple_self ℚ (zeta 3))
  have m : zeta 39 ^ 13 = zeta 3 := zeta_multiple 13 3 (by decide)
  rw [← m,map_pow,g,← pow_mul,mul_comm a.val,pow_mul,m] at f
  have p : IsPrimitiveRoot (zeta 3) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have e := (p.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mp (f.trans (pow_one _).symm)
  rw [← p.eq_orderOf] at e
  have orbit : ∀ i : Fin 39, i.val.Coprime 39 → i.val ≡ 1 [MOD 3] →
      ∃ j : Fin 12, i.val ≡ 7^j.val [MOD 39] := by decide +kernel
  obtain ⟨j,hj⟩ := orbit a c e
  exact fixes_power (by decide : 0 < 39) (by decide : Nat.Coprime 39 7) le fixed σ g j.val hj x hx

end CatLib.WZW.TypeE6
