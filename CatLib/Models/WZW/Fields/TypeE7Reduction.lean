/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:20:10 +08:00
-/
module

public import CatLib.Models.WZW.Fields.CyclotomicReduction
public import CatLib.Models.WZW.Fields.TypeE7Dimension

/-! # Six intermediate heights for E₇ by reduction of cyclotomic integers -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₇.shiftedLevel k
local notation "N" => 2*E₇.shiftedLevel k
local notation "X" => vector hk
set_option maxRecDepth 5000
open SlTwo (realField)
open CyclotomicReduction (pairs)

theorem vector_pairs : ((X).qdim : ℂ) = pairs heights (N) (v k) := by
  rw [vector_dimension,pairs,Fin.sum_ofFn]
  apply sum_congr rfl
  intro i _
  have b : heights i ≤ (N) := by
    have h : ∀ j, heights j ≤ 27 := by decide +kernel
    have := h i
    change _ ≤ 2*(k+18)
    omega
  congr 1
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,Nat.sub_add_cancel b]
  exact (v_primitive k).pow_eq_one

theorem residue (lo : 4 ≤ k) (hi : k < 10) (σ : ℂ ≃+* ℂ) (a : Fin (N))
    (c : a.val.Coprime (N)) (g : σ (v k) = v k ^ a.val)
    (fix : σ (pairs heights (N) (v k) ^ 2) = pairs heights (N) (v k) ^ 2) :
    a.val%κ = 1 ∨ a.val%κ + 1 = κ := by
  have ks : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases ks with rfl|rfl|rfl|rfl|rfl|rfl
  · let : Fact (Nat.Prime 89) := ⟨by decide⟩
    have root : IsPrimitiveRoot (9 : ZMod 89) 44 :=
      IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) (by
        have test : ∀ i : Fin 44, 0 < i.val → (9 : ZMod 89) ^ i.val ≠ 1 := by decide +kernel
        exact fun i u b => test ⟨i,b⟩ u)
    have test : ∀ i : Fin 44, i.val.Coprime 44 →
        pairs heights 44 ((9 : ZMod 89)^i.val) ^ 2 = pairs heights 44 (9 : ZMod 89) ^ 2 →
        i.val%22 = 1 ∨ i.val%22+1 = 22 := by decide +kernel
    exact test a c (CyclotomicReduction.square (m := 44) (v_primitive 4) (by decide)
      root heights σ (e := a.val) g fix)
  · let : Fact (Nat.Prime 139) := ⟨by decide⟩
    have root : IsPrimitiveRoot (8 : ZMod 139) 46 :=
      IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) (by
        have test : ∀ i : Fin 46, 0 < i.val → (8 : ZMod 139) ^ i.val ≠ 1 := by decide +kernel
        exact fun i u b => test ⟨i,b⟩ u)
    have test : ∀ i : Fin 46, i.val.Coprime 46 →
        pairs heights 46 ((8 : ZMod 139)^i.val) ^ 2 = pairs heights 46 (8 : ZMod 139) ^ 2 →
        i.val%23 = 1 ∨ i.val%23+1 = 23 := by decide +kernel
    exact test a c (CyclotomicReduction.square (m := 46) (v_primitive 5) (by decide)
      root heights σ (e := a.val) g fix)
  · let : Fact (Nat.Prime 97) := ⟨by decide⟩
    have root : IsPrimitiveRoot (25 : ZMod 97) 48 :=
      IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) (by
        have test : ∀ i : Fin 48, 0 < i.val → (25 : ZMod 97) ^ i.val ≠ 1 := by decide +kernel
        exact fun i u b => test ⟨i,b⟩ u)
    have test : ∀ i : Fin 48, i.val.Coprime 48 →
        pairs heights 48 ((25 : ZMod 97)^i.val) ^ 2 = pairs heights 48 (25 : ZMod 97) ^ 2 →
        i.val%24 = 1 ∨ i.val%24+1 = 24 := by decide +kernel
    exact test a c (CyclotomicReduction.square (m := 48) (v_primitive 6) (by decide)
      root heights σ (e := a.val) g fix)
  · let : Fact (Nat.Prime 101) := ⟨by decide⟩
    have root : IsPrimitiveRoot (4 : ZMod 101) 50 :=
      IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) (by
        have test : ∀ i : Fin 50, 0 < i.val → (4 : ZMod 101) ^ i.val ≠ 1 := by decide +kernel
        exact fun i u b => test ⟨i,b⟩ u)
    have test : ∀ i : Fin 50, i.val.Coprime 50 →
        pairs heights 50 ((4 : ZMod 101)^i.val) ^ 2 = pairs heights 50 (4 : ZMod 101) ^ 2 →
        i.val%25 = 1 ∨ i.val%25+1 = 25 := by decide +kernel
    exact test a c (CyclotomicReduction.square (m := 50) (v_primitive 7) (by decide)
      root heights σ (e := a.val) g fix)
  · let : Fact (Nat.Prime 157) := ⟨by decide⟩
    have root : IsPrimitiveRoot (125 : ZMod 157) 52 :=
      IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) (by
        have test : ∀ i : Fin 52, 0 < i.val → (125 : ZMod 157) ^ i.val ≠ 1 := by decide +kernel
        exact fun i u b => test ⟨i,b⟩ u)
    have test : ∀ i : Fin 52, i.val.Coprime 52 →
        pairs heights 52 ((125 : ZMod 157)^i.val) ^ 2 = pairs heights 52 (125 : ZMod 157) ^ 2 →
        i.val%26 = 1 ∨ i.val%26+1 = 26 := by decide +kernel
    exact test a c (CyclotomicReduction.square (m := 52) (v_primitive 8) (by decide)
      root heights σ (e := a.val) g fix)
  · let : Fact (Nat.Prime 109) := ⟨by decide⟩
    have root : IsPrimitiveRoot (36 : ZMod 109) 54 :=
      IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) (by
        have test : ∀ i : Fin 54, 0 < i.val → (36 : ZMod 109) ^ i.val ≠ 1 := by decide +kernel
        exact fun i u b => test ⟨i,b⟩ u)
    have test : ∀ i : Fin 54, i.val.Coprime 54 →
        pairs heights 54 ((36 : ZMod 109)^i.val) ^ 2 = pairs heights 54 (36 : ZMod 109) ^ 2 →
        i.val%27 = 1 ∨ i.val%27+1 = 27 := by decide +kernel
    exact test a c (CyclotomicReduction.square (m := 54) (v_primitive 9) (by decide)
      root heights σ (e := a.val) g fix)

variable [Fintype (SimpleClass (W .E₇ k))]
local notation "F" => fusionBasedRingData (C := W E₇ k) ℂ

theorem global_field (h : 4 ≤ k) : (F).globalFPField = realField κ := by
  by_cases large : 10 ≤ k
  · exact global_large large
  have u := (field_bounds (t := E₇) (k := k)).1
  rw [show E₇.lacing = 1 from rfl,one_mul] at u
  have p : 1 < κ := by change 1 < k+18; omega
  have alg := real_algebraic (by omega : 0 < κ)
  refine le_antisymm u (galois_inclusion alg (u.trans alg) ?_)
  intro σ fix
  obtain ⟨a,c,g⟩ := power_exists (by omega : 0 < (N)) σ
  rw [fixes_real_iff p (by omega : 0 < (N)) (dvd_mul_left _ _) σ g]
  have m := (global_le_iff _).mp (le_refl (F).globalFPField) (vector (k := k) (by omega))
  rw [vector_pairs] at m
  exact residue h (by omega) σ a c g (fix _ m)

end CatLib.WZW.TypeE7
