/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:15:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionMiddle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.FinCases

/-! # Invariance of the rigidity index

The two central dimensions sum to the total dimension of the arms.
Consequently the changes in the three centralizers exactly compensate
for the change in the square of the central dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def rigid (A B T : End ℂ V) := (finrank ℂ V)^2 < cent A + cent B + cent T

def simplePair (A T : End ℂ V) := ∀ M : Submodule ℂ V,
  (∀ x ∈ M, A x ∈ M) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

private theorem squares {m n a b c : ℕ} (e : m+n = a+b+c)
    (a₁ : a ≤ m) (b₁ : b ≤ m) (c₁ : c ≤ m) (a₂ : a ≤ n) (b₂ : b ≤ n) (c₂ : c ≤ n) :
    (m-a)^2 + (m-b)^2 + (m-c)^2 + n^2 =
    (n-a)^2 + (n-b)^2 + (n-c)^2 + m^2 := by
  zify [a₁,b₁,c₁,a₂,b₂,c₂] at e ⊢
  nlinarith [congrArg (fun t : ℤ => t * ((m : ℤ) - n)) e]

namespace Frame
variable {W : Fin 3 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {q : ℂ} (F : Frame V W q)

theorem simple_iff : F.Simple ↔ simplePair F.X F.T := by
  constructor
  · intro h M x t
    apply h
    intro i v hv
    fin_cases i
    · have e := M.sub_mem (x v hv) hv
      rwa [F.X_apply,add_sub_cancel_left] at e
    · have e := M.sub_mem (t v hv) (x v hv)
      rwa [F.T_split,add_sub_cancel_left] at e
    · have e := M.sub_mem (M.smul_mem q hv) (t v hv)
      rwa [F.T_apply,sub_sub_cancel] at e
  · intro h M st
    apply h
    · intro x hx
      rw [F.X_apply]
      exact M.add_mem hx (st 0 x hx)
    · intro x hx
      rw [F.T_apply]
      exact M.sub_mem (M.smul_mem _ hx) (st 2 x hx)

variable [FiniteDimensional ℂ V] [∀ i, FiniteDimensional ℂ (W i)]

theorem reflect_rigid (s : F.Simple) (big : 1 < finrank ℂ V)
    (hq : IsOfFinOrder q) (h : F.Full) (a : cyclotomic F.X)
    (b : cyclotomic (F.Y a)) (c : cyclotomic F.T) (r : rigid F.X (F.Y a) F.T) :
    let G := F.reflect (root_ne hq)
    ∃ a' : cyclotomic G.X, cyclotomic (G.Y a') ∧ cyclotomic G.T ∧ rigid G.X (G.Y a') G.T := by
  let G := F.reflect (root_ne hq)
  have k := F.reflect_full (root_ne hq) s big h
  obtain ⟨a',e⟩ := F.change_X hq h k a
  obtain ⟨b',f⟩ := F.change_Y a hq a' h k b
  obtain ⟨c',g⟩ := F.change_T hq h k c
  refine ⟨a',b',c',?_⟩
  have d := F.dimensions s big
  rw [Fin.sum_univ_three] at d
  have m (i) := LinearMap.finrank_le_finrank_of_injective (h.inj i)
  have n (i) := LinearMap.finrank_le_finrank_of_injective (k.inj i)
  have sq := squares d (m 0) (m 1) (m 2) (n 0) (n 1) (n 2)
  unfold rigid at *
  omega

end Frame

end CatLib.Frobenius.Reflection
