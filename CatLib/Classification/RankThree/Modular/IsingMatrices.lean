/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:55:39 +08:00
-/
module

public import CatLib.Classification.RankThree.Modular.IsingIndicator
public import CatLib.Models.Ising.ChargeRibbon
public import CatLib.Modular.JointRealization

/-! # Testing raw S and T in the Ising family

Only two entries of the proposed vacuum row are specified. No
symmetry, fusion ring, modular group relations, diagonal invertibility
or positivity is required in advance.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
open Ising (spinSign)

theorem ising_spin_sign {d : ℂ} (hd : d ^ 2 = 2) :
    ∃ b : Bool, d = (spinSign b 2 : ℂ) * Ising.dimension 2 := by
  have h₂ : Ising.dimension 2 ^ 2 = 2 := by
    rw [Ising.dimension_spin]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans h₂.symm) with eq | eq
  · exact ⟨false, by simp [spinSign, eq]⟩
  · exact ⟨true, by simp [spinSign, eq]⟩

variable {I : Type*} {S : Matrix I I ℂ} {T : I → ℂ} (e : Fin 3 ≃ I)
local notation "d" => S (e 0) (e 2)

/-- The S-matrix, fermion and spin constraints together are necessary
and sufficient, including when the spin dimension is negative. -/
theorem jointRealizable_ising_iff (h₁ : S (e 0) (e 1) = 1) (h₂ : d ^ 2 = 2) :
    JointRealizable (e 0) S T ↔
      (∀ i j, S (e i) (e j) = !![1, 1, d; 1, 1, -d; d, -d, 0] i j) ∧
      T (e 0) = 1 ∧ T (e 1) = -1 ∧ T (e 2) ^ 8 = -1 := by
  classical
  constructor
  · intro r
    let := Fintype.ofEquiv (Fin 3) e
    obtain ⟨D,hu,hs,ht,hr⟩ := (jointRealizable_iff _ _ _).mp r
    have h : D.IsingVacuumRow e :=
      ⟨hu.symm, by rw [hu,hs,h₁], by rw [hu,hs,h₂]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      simpa only [hu,hs] using h.matrix i j
    · rw [← ht, ← hu, D.T_vacuum, Units.val_one]
    · apply inv_injective
      rw [← ht, ← Units.val_inv_eq_inv_val, h.fermion_twist, inv_neg, inv_one]
    · apply inv_injective
      rw [← inv_pow, ← ht, ← Units.val_inv_eq_inv_val, h.spin_twist_of_realizable hr,
        inv_neg, inv_one]
  · rintro ⟨M,t₀,t₁,t₂⟩
    obtain ⟨b,hb⟩ := ising_spin_sign h₂
    let θ := (spinSign b 2 : ℂ) * (T (e 2))⁻¹
    have hθ : θ ^ 8 = -1 := by
      unfold θ
      rw [mul_pow, inv_pow, t₂]
      cases b <;> norm_num [spinSign]
    obtain ⟨X,r,f,hm,hu,hs,ht⟩ := Ising.exists_signed_data θ hθ b
    let E := e.symm.trans f
    refine ⟨X.C, inferInstance, inferInstance, r, E, hm, by simpa [E] using hu, ?_, ?_⟩
    · intro i j
      obtain ⟨p,rfl⟩ := e.surjective i
      obtain ⟨q,rfl⟩ := e.surjective j
      simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, hs]
      rw [M, hb]
      cases b <;> fin_cases p <;> fin_cases q <;> norm_num [Ising.S,spinSign]
    · intro i
      obtain ⟨p,rfl⟩ := e.surjective i
      simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, ht]
      cases b <;> fin_cases p <;> simp [spinSign, t₀, t₁, θ]

end CatLib.ModularDatum
