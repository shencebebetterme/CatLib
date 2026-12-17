/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:18:49 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFDeterminant
public import CatLib.Modular.WZW.TypeFOrder
public import CatLib.Modular.WZW.ProbeTests

/-! # Separation of the four remaining terms of the F₄ vector square

A test vanishing on three rows isolates the term with short-root
index seven. The twist and its inverse then separate the remaining
three rows. Only the support condition and linear moment tests are
required, so this applies also to closed-alcove labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType (closedLabel)
open VectorSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "W" => Weight DynkinType.F₄ (k+1)
local notation "V" => vector hk
local notation "T" => v k

private theorem row_eq (x : W) (p : Fin 12 → ℕ) (e : position x.val = p) :
    2 + ∑ j, y k x.val j = value (T) p := by
  simp only [y, letter_eq, e, value]

private theorem base_eq : position (V).val = base := by
  change position (Pi.single 3 1) = base
  decide +kernel

private theorem row_position (x : W) (i : Fin 12) (h : x.degree = (V).degree + eps i)
    (p : Fin 12 → ℕ) (hp : ∀ j, (base j : ℤ) + twicePair (eps i) j = (p j : ℤ)) :
    position x.val = p := by
  ext j
  apply Nat.cast_injective (R := ℤ)
  rw [position_shift (V).val x.val i h, base_eq hk, hp]

private theorem det_test (f r g : W → ℂ) (ho : (1 : W → ℂ) ∈ tests f)
    (hr : r ∈ tests f) (hi : (fun x => (r x)⁻¹) ∈ tests f) (hg : g ∈ tests f) :
    (fun x => det (T) (r x) (g x)) ∈ tests f := by
  let S := tests f
  let d₀ := (T)^14 - 1
  let d₁ := (T)^12 - 1
  let e₀ := ((T)^14)⁻¹ - 1
  let e₁ := ((T)^12)⁻¹ - 1
  let h₀ := value (T) row₀ - value (T) base
  let h₁ := value (T) row₁ - value (T) base
  simpa only [Pi.sub_def,Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one,det,d₀,d₁,e₀,e₁,h₀,h₁]
    using S.sub_mem (S.sub_mem
      (S.smul_mem (d₀*e₁-d₁*e₀) (S.sub_mem hg (S.smul_mem (value (T) base) ho)))
      (S.smul_mem (h₀*e₁-h₁*e₀) (S.sub_mem hr ho)))
      (S.smul_mem (d₀*h₁-d₁*h₀) (S.sub_mem hi ho))

theorem residual_zero (f r : W → ℂ)
    (h0 : r (closedLabel (V)) = 1)
    (hs : ∀ (x : W) (i : Fin 12), x.degree = (V).degree + eps i →
      r x = (T) * letter k (V).val i)
    (supp : ∀ x, f x ≠ 0 → x = closedLabel (V) ∨
      ∃ i, (i = 0 ∨ i = 1 ∨ i = 7) ∧ x.degree = (V).degree + eps i)
    (ho : (1 : W → ℂ) ∈ tests f)
    (hr : r ∈ tests f) (hi : (fun x => (r x)⁻¹) ∈ tests f)
    (hp : (fun x : W => 2 + ∑ j, y k x.val j) ∈ tests f) (x : W) : f x = 0 := by
  let g (x : W) := det (T) (r x) (2 + ∑ j, y k x.val j)
  have hg : g ∈ tests f := det_test f r _ ho hr hi hp
  have smaller (z : W) (hz : f z ≠ 0) :
      z = closedLabel (V) ∨ ∃ i, (i = 0 ∨ i = 1) ∧ z.degree = (V).degree + eps i := by
    rcases supp z hz with h | ⟨i,hj,h⟩
    · exact Or.inl h
    rcases hj with h₀ | h₁ | rfl
    · exact Or.inr ⟨_, Or.inl h₀, h⟩
    · exact Or.inr ⟨_, Or.inr h₁, h⟩
    have he : g z ≠ 0 := by
      unfold g
      rw [hs z 7 h, letter_eq, base_eq hk,
        row_eq z _ (row_position hk z 7 h row₇ (by decide +kernel)),← pow_succ']
      exact det_seven hk
    apply (he (tests_single f hg z hz ?_)).elim
    intro u hu gu
    unfold g at gu
    rcases supp u hu with rfl|⟨j,hj,h'⟩
    · rw [h0,row_eq _ _ (base_eq hk)] at gu
      exact (gu (det_base _)).elim
    rw [hs u j h',letter_eq,base_eq hk, ← pow_succ'] at gu
    rcases hj with rfl|rfl|rfl
    · rw [row_eq u _ (row_position hk u 0 h' row₀ (by decide +kernel))] at gu
      exact (gu (det_zero _)).elim
    · rw [row_eq u _ (row_position hk u 1 h' row₁ (by decide +kernel))] at gu
      exact (gu (det_one _)).elim
    exact Weight.degree_injective (h'.trans h.symm)
  have hne (i : Fin 12) := twist_ne_one k (V) i
  have hn : (T)*letter k (V).val 0 ≠ (T)*letter k (V).val 1 := by
    intro e
    exact (show (0 : Fin 12) ≠ 1 by decide) (letter_injOn k (V)
      (show DynkinType.F₄.signedLevel (eps 0) = 1 by rw [eps_level]; rfl)
      (show DynkinType.F₄.signedLevel (eps 1) = 1 by rw [eps_level]; rfl)
      (mul_left_cancel₀ (v_ne_zero k) e))
  refine tests_three f ho hr hi (hne 0) (hne 1) hn ?_ ?_ x
  · intro z hz
    rcases smaller z hz with rfl | ⟨i,hi',h⟩
    · rw [h0]
      exact ⟨one_ne_zero, Or.inl rfl⟩
    rw [hs z i h]
    refine ⟨mul_ne_zero (v_ne_zero _) (letter_ne_zero _ _ _),Or.inr ?_⟩
    rcases hi' with rfl|rfl <;> simp
  intro z w hz hw e
  rcases smaller z hz with rfl|⟨i,h₁,hi'⟩ <;> rcases smaller w hw with rfl|⟨j,h₂,hj⟩
  · rfl
  · exact (hne j ((hs w j hj).symm.trans (e.symm.trans h0))).elim
  · exact (hne i ((hs z i hi').symm.trans (e.trans h0))).elim
  rw [hs z i hi',hs w j hj] at e
  have h : i = j := by
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · rfl
    · exact (hn e).elim
    · exact (hn e.symm).elim
    · rfl
  subst j
  exact Weight.degree_injective (hi'.trans hj.symm)

end CatLib.WZW.TypeF
