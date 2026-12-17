/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:30:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColoredBraid

/-! # Induction on braids between matching colored words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {n : ℕ} {u v : Fin n → I}

theorem matching_inverse {b : GroupOn n} (h : v ∘ endpointPerm n b = u) :
    u ∘ endpointPerm n b⁻¹ = v := by
  rw [← h,map_inv]
  simp [Function.comp_def]

theorem block_inverse {C : Type*} [Category* C] [MonoidalCategory C] [HasZeroMorphisms C]
    [BraidedCategory C] (F : I → C) [HasBiproduct F]
    {b : GroupOn n} (h : v ∘ endpointPerm n b = u) :
    block F u v b ≫ block F v u b⁻¹ = 𝟙 _ := by
  rw [← block_mul F u v u b⁻¹ b h, inv_mul_cancel]
  simp [block,move]

theorem swap_zero (w : Fin n → I) (a b : I) :
    append (append w b) a ∘ endpointPerm (n+2) (generator (n+2) ⟨0,by omega⟩) =
      append (append w a) b := by
  rw [endpointPerm,lift_generator,AdjacentRelations.transposition,dite_eq_left (by simp)]
  change append (append w b) a ∘ Equiv.swap 0 (Fin.succ 0) = _
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.comp_apply,Equiv.swap_apply_left]; rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rw [Function.comp_apply,Equiv.swap_apply_right]; rfl
    | succ k =>
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Fin.ext_iff])]
      rfl

theorem swap_succ (w : Fin n → I) (a : I) (i : Fin (n-1)) :
    append w a ∘ endpointPerm (n+1) (generator (n+1) ⟨i.val+1,by omega⟩) =
      append (w ∘ endpointPerm n (generator n i)) a := by
  rw [endpointPerm,lift_generator,endpointPerm,lift_generator,
    AdjacentRelations.transposition,dite_eq_left (by dsimp; omega),
    AdjacentRelations.transposition,dite_eq_left (by omega)]
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])]
    rfl
  | succ j =>
    change append w a _ = append w a (Fin.succ (Equiv.swap (⟨i.val,by omega⟩ : Fin n)
      ⟨i.val+1,by omega⟩ j))
    rw [(Fin.succ_injective n).map_swap]
    rfl

theorem block_induction (P : ∀ {m : ℕ}, (Fin m → I) → (Fin m → I) → GroupOn m → Prop)
    (one : ∀ {m} (w : Fin m → I), P w w 1)
    (last : ∀ {m} (w : Fin m → I) (a b : I), P (append (append w a) b)
      (append (append w b) a) (generator (m+2) ⟨0,by omega⟩))
    (step : ∀ {m} (w z : Fin m → I) (a : I) (i : Fin (m-1)),
      P w z (generator m i) →
      P (append w a) (append z a) (generator (m+1) ⟨i.val+1,by omega⟩))
    (comp : ∀ {m} (w y z : Fin m → I) (a b : GroupOn m),
      y ∘ endpointPerm m b = w → z ∘ endpointPerm m a = y →
      P w y b → P y z a → P w z (a*b))
    (inv : ∀ {m} (w z : Fin m → I) (b : GroupOn m),
      z ∘ endpointPerm m b = w → P w z b → P z w b⁻¹)
    (b : GroupOn n) (h : v ∘ endpointPerm n b = u) : P u v b := by
  have gen (m : ℕ) (w : Fin m → I) (i : Fin (m-1)) :
      P (w ∘ endpointPerm m (generator m i)) w (generator m i) := by
    induction m with
    | zero => exact Fin.elim0 i
    | succ m ih =>
      have e (k : ℕ) (f : Fin (k+1) → I) : f = append (f ∘ Fin.succ) (f 0) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [e m w]
      obtain ⟨i,hi⟩ := i
      cases i with
      | zero =>
        cases m with
        | zero => omega
        | succ m =>
          rw [e m (w ∘ Fin.succ),swap_zero]
          exact last _ _ _
      | succ i =>
        rw [swap_succ _ _ (⟨i,by omega⟩ : Fin (m-1))]
        exact step _ _ _ _ (ih _ _)
  have hb : b ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator,PresentedGroup.closure_range_of]
    trivial
  induction hb using Subgroup.closure_induction generalizing u v with
  | mem _ hi => obtain ⟨i,rfl⟩ := hi; rw [← h]; exact gen n v i
  | one => rw [← h,map_one]; exact one v
  | mul a b _ _ ha hb =>
    rw [map_mul] at h
    exact comp u (v ∘ endpointPerm n a) v a b h rfl (hb h) (ha rfl)
  | inv a _ ha =>
    have he := matching_inverse h
    rw [inv_inv] at he
    exact inv v u a he (ha he)

end CatLib.Frobenius.ColoredBraid
