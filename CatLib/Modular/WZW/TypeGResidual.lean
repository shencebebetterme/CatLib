/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:07:40 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGTest
public import CatLib.Modular.WZW.ProbeTests

/-! # Four tests for a G₂ vector product

After reversing negative edges, the possible summands are the original
label and up to three positive short-root shifts. The adjusted character
test singles out the highest shift. The constant function, the twist and
its inverse separate the remaining three.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "L" => Weight G₂ k
local notation "W" => Weight G₂ (k+1)
local notation "V" => vector hk
local notation "P" => G₂.probeValue k (Weight.integrableModule (V))

theorem residual_zero (a : L) (f r : W → ℂ)
    (h0 : r (closedLabel a) = 1)
    (hs : ∀ (x : W) (i : Fin 3), x.degree = a.degree + eps i → r x = v k * letter k a.val i)
    (supp : ∀ x, f x ≠ 0 → x = closedLabel a ∨ ∃ i, x.degree = a.degree + eps i)
    (ho : (1 : W → ℂ) ∈ tests f)
    (hr : r ∈ tests f) (hi : (fun x => (r x)⁻¹) ∈ tests f)
    (hp : (fun x : W => (P) x.val) ∈ tests f) (x : W) : f x = 0 := by
  let p := letter k a.val 0
  let g (y : W) := (P) y.val - (P) a.val - correction (v k) p (r y)
  let S := tests f
  have d := S.sub_mem hr ho
  have e := S.sub_mem ho hi
  have hc : (fun y => correction (v k) p (r y)) ∈ S := by
    have h := S.smul_mem (v k - 1) (S.add_mem
      (S.add_mem (S.smul_mem ((v k+1)/v k) (S.add_mem d e)) (S.smul_mem (v k*p)⁻¹ d))
      (S.smul_mem p e))
    convert h using 1
    ext y
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,
      correction,div_eq_mul_inv]
    ring
  have hg : g ∈ S := by
    simpa only [Pi.sub_def,Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one,g] using
      S.sub_mem (S.sub_mem hp (S.smul_mem ((P) a.val) ho)) hc
  have test (y : W) (i : Fin 3) (he : y.degree = a.degree + eps i) : g y ≠ 0 ↔ i = 0 := by
    dsimp only [g,p]
    rw [hs y i he]
    exact shift_test hk a y.val i he
  have smaller (y : W) (hy : f y ≠ 0) :
      y = closedLabel a ∨ ∃ i : Fin 3, i ≠ 0 ∧ y.degree = a.degree + eps i := by
    rcases supp y hy with h | ⟨i,h⟩
    · exact Or.inl h
    refine Or.inr ⟨i,fun hi0 => ?_,h⟩
    subst i
    apply (test y 0 h).mpr rfl
    apply tests_single f hg y hy
    intro z hz hgz
    rcases supp z hz with rfl | ⟨j,hj⟩
    · exact (hgz (by unfold g; rw [h0,correction_one,sub_zero]; exact sub_self _)).elim
    have := (test z j hj).mp hgz
    subst j
    exact Weight.degree_injective (hj.trans h.symm)
  have hv := v_ne_zero k
  have hn := (letter_bounds k a).2.2.2
  refine tests_three f ho hr hi (hn 1) (hn 2)
    (fun h => (letter_bounds k a).2.2.1 (mul_left_cancel₀ hv h)) ?_ ?_ x
  · intro y hy
    rcases smaller y hy with rfl|⟨i,ne,h⟩
    · rw [h0]
      exact ⟨one_ne_zero,Or.inl rfl⟩
    rw [hs y i h]
    refine ⟨mul_ne_zero hv (letter_ne_zero _ _ _),Or.inr ?_⟩
    fin_cases i
    · exact (ne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  intro y z hy hz e
  rcases smaller y hy with rfl|⟨i,_,hi⟩ <;> rcases smaller z hz with rfl|⟨j,_,hj⟩
  · rfl
  · exact (hn j ((hs z j hj).symm.trans (e.symm.trans h0))).elim
  · exact (hn i ((hs y i hi).symm.trans (e.trans h0))).elim
  rw [hs y i hi,hs z j hj] at e
  obtain rfl := letter_injective k a (mul_left_cancel₀ hv e)
  exact Weight.degree_injective (hi.trans hj.symm)

end CatLib.WZW.TypeG
