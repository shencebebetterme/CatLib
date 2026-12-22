/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:28:28 +08:00
-/
module

public import CatLib.Models.WZW.Fields.RealCyclotomic
public import CatLib.Models.WZW.Fields.Stabilizer

/-! # Inversion and powers in the stabilizer of the Verlinde field -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

theorem zeta_conjugate (m : ℕ) : conj (zeta m) = (zeta m)⁻¹ := by
  rw [zeta, ← Complex.exp_neg, ← Complex.exp_conj]
  simp [map_ofNat,neg_div]

theorem inverse_obstruction {t : DynkinType} {k m : ℕ}
    (le : eigenvalueField t k ≤ cyclotomic m)
    (ne : ∃ a : Weight t k, t.charge k a ≠ a)
    (σ : ℂ ≃+* ℂ) (fix : ∀ x ∈ eigenvalueField t k, σ x = x) :
    σ (zeta m) ≠ (zeta m)⁻¹ := by
  intro g
  obtain ⟨a,ha⟩ := ne
  apply ha
  apply (quantumModel t k).labels.injective
  rw [quantumModel_labels_charge]
  apply (verlindeField_real_iff _ (quantumModel t k).modular.modular).mp
  intro x hx
  exact (cyclotomic_agree (starRingAut : ℂ ≃+* ℂ) σ
    ((zeta_conjugate m).trans g.symm) (le hx)).trans (fix x hx)


theorem cyclotomic_three {t : DynkinType} {k : ℕ}
    (le : eigenvalueField t k ≤ cyclotomic 3)
    (ne : ∃ a : Weight t k, t.charge k a ≠ a) :
    eigenvalueField t k = cyclotomic 3 := by
  apply cyclotomic_eq_of_fixed (by decide) _ le
  intro σ fix
  obtain ⟨j,c,g⟩ := power_exists (by decide : 0 < 3) σ
  have h : ∀ j : Fin 3, j.val.Coprime 3 → j.val = 1 ∨ j.val = 2 := by decide
  rcases h j c with e|e
  · rw [g,e,pow_one]
  exfalso
  apply inverse_obstruction le ne σ fix
  rw [g,e]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one

theorem fixes_power {K : IntermediateField ℚ ℂ} {m e : ℕ} (hm : 0 < m) (cop : m.Coprime e)
    (le : K ≤ cyclotomic m) (fixed : ∀ σ : ℂ ≃+* ℂ, σ (zeta m) = zeta m ^ e → FixesField K σ)
    (τ : ℂ ≃+* ℂ) {a : ℕ} (g : τ (zeta m) = zeta m ^ a)
    (j : ℕ) (h : a ≡ e^j [MOD m]) : FixesField K τ := by
  have prim : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism hm cop
  have hs := hσ _ prim.pow_eq_one
  have p : ∀ l : ℕ, ∃ f : ℂ ≃+* ℂ, f (zeta m) = zeta m ^ (e^l) ∧ FixesField K f := by
    intro l
    induction l with
    | zero => exact ⟨RingEquiv.refl _,by simp,fun _ _ => rfl⟩
    | succ l ih =>
      obtain ⟨f,u,v⟩ := ih
      refine ⟨σ.toRingEquiv.trans f,?_,fun x hx => ?_⟩
      · change f (σ _) = _
        rw [hs,map_pow,u,pow_succ e,pow_mul]
      change f (σ.toRingEquiv x) = _
      rw [fixed _ hs x hx,v x hx]
  obtain ⟨f,u,v⟩ := p j
  intro x hx
  exact (cyclotomic_agree τ f (g.trans ((pow_eq_pow_of_modEq h prim.pow_eq_one).trans u.symm))
    (le hx)).trans (v x hx)

end CatLib.WZW
