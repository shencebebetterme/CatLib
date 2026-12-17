/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:19:39 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8FiveTests
public import CatLib.Modular.WZW.TypeE8AdjointAffine
public import CatLib.Modular.WZW.TypeE8Steps

/-! # Matching a folded adjoint row with its five candidate weights -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

namespace Five
open CyclotomicCheck
variable (T : Five)

/-- The top shift and its reflected representative have the same
coordinates for all four tests. -/
def Represents (a : L) (x : W) (i : Fin 5) : Prop :=
  x.degree = a.degree + eps (T.idx i) ∨ (i = 0 ∧ x = closedLabel a ∧ E₈.level a.val = k)

private theorem top_excluded (a : L) (x : W) (he : E₈.level a.val = k)
    (hx : x.degree = a.degree + eps 0) : False := by
  have h := level_eq_add a x 0 hx
  have := x.property
  rw [he, show stepLevel 0 = 2 by rfl] at h
  omega

theorem unique (h : T.Valid) (a : L) (x y : W) (i : Fin 5)
    (hx : T.Represents a x i) (hy : T.Represents a y i) : x = y := by
  rcases hx with ex|⟨rfl,rfl,hl⟩
  · rcases hy with ey|⟨rfl,rfl,hl⟩
    · exact Weight.degree_injective (ex.trans ey.symm)
    exact (top_excluded a x hl (by rwa [h.top] at ex)).elim
  rcases hy with ey|⟨_,rfl,_⟩
  · exact (top_excluded a y hl (by rwa [h.top] at ey)).elim
  rfl

theorem target_eq (h : T.Valid) (a : L) (ha : a.val = T.source) (x : W) (i : Fin 5)
    (hx : x.degree = a.degree + eps (T.idx i)) : x.val = T.target i := by
  ext j
  apply Nat.cast_injective (R := ℤ)
  rw [h.degree,← ha]
  exact congrFun hx j

theorem top_target (h : T.Valid) : T.target 0 = T.source + E₈.adjointLabel := by
  ext j
  have hj := h.degree 0 j
  rw [h.top,eps_0] at hj
  rw [Pi.add_apply,adjointLabel_E₈]
  fin_cases j <;> simp at hj ⊢ <;> omega

private theorem congr_tests {f u w : W → ℂ} (hu : u ∈ tests f)
    (he : ∀ x, f x ≠ 0 → u x = w x) : w ∈ tests f := by
  refine Eq.trans (b := ∑ x, f x * u x) ?_ hu
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hz : f x = 0
  · rw [hz,zero_mul,zero_mul]
  rw [he x hz]

theorem solve_support (h : T.Valid) (hk : 4 ≤ k) (hg : T.Regular (v k))
    (a : L) (ha : a.val = T.source) (f R : W → ℂ)
    (hR : ∀ (x : W) i, x.degree = a.degree + eps i → R x = letter k a.val 0 / letter k a.val i)
    (ht : E₈.level a.val = k → R (closedLabel a) = 1)
    (hs : ∀ x, f x ≠ 0 → (x = closedLabel a ∧ E₈.level a.val = k) ∨
      ∃ i, x.degree = a.degree + eps (T.idx i))
    (hu : ∀ (x : W) i, (i = 3 ∨ i = 4) → x.degree = a.degree + eps (T.idx i) →
      f x ≠ 0 → ∃ c : L, x = closedLabel c ∧ f x = -(c.qdim : ℂ))
    (ho : (1 : W → ℂ) ∈ tests f) (hr : R ∈ tests f)
    (hi : (fun x => (R x)⁻¹) ∈ tests f)
    (hp : (fun x : W => 8 + ∑ j, y k x.val j) ∈ tests f) : ∀ x, f x = 0 := by
  have reps (x : W) (hx : f x ≠ 0) : ∃ i, T.Represents a x i := by
    rcases hs x hx with he|⟨i,he⟩
    · exact ⟨0,Or.inr ⟨rfl,he⟩⟩
    exact ⟨i,Or.inl he⟩
  choose! j hj using reps
  have he (x : W) (hx : f x ≠ 0) : R x = ev (v k) (T.r (j x)) := by
    rcases hj x hx with e|⟨e,rfl,hl⟩
    · rw [hR x _ e,ha,T.ratio_eq h]
    rw [ht hl,e,Five.r,ev_mono,Five.gap,h.top,sub_self,Int.toNat_zero,pow_zero]
  refine T.solve h hk hg f j (fun x y hx hy e =>
    T.unique h a x y _ (hj x hx) (e.symm ▸ hj y hy)) ?_ ho (congr_tests hr he)
    (congr_tests hi (fun x hx => congrArg Inv.inv (he x hx))) ?_
  · intro x hx hi
    have he' := (hj x hx).resolve_right (fun h => by have := h.1;omega)
    obtain ⟨c,rfl,hc⟩ := hu x (j x) hi he' hx
    exact ⟨c,T.target_eq h a ha _ _ he',hc⟩
  have hp' : (fun x : W => v k ^ 40 * ∑ i, y k x.val i) ∈ tests f := by
    simpa only [Pi.sub_def,Pi.smul_def,smul_eq_mul,Pi.one_def,mul_one,add_sub_cancel_left]
      using (tests f).smul_mem (v k ^ 40)
        ((tests f).sub_mem hp ((tests f).smul_mem (8 : ℂ) ho))
  refine congr_tests hp' fun x hx => ?_
  rw [← T.probe_eq h]
  rcases hj x hx with e|⟨e,rfl,hl⟩
  · rw [T.target_eq h a ha x _ e]
  have eq := add_left_cancel (adjoint_probe_affine (by omega : 2 ≤ k) a hl)
  rw [e,T.top_target h,← ha]
  exact congrArg (v k ^ 40 * ·) eq

end Five

end CatLib.WZW.TypeE8
