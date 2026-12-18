/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:55:30 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Tensors

/-! # Monomial formula for each Artin generator -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open CategoryTheory MonoidalCategory BraidedCategory GradedVec TwistedGradedVec ArtinBraid
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {X Y Z : Center (TwistedGradedVec ω h)}
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "C" => Center (TwistedGradedVec ω h)

variable {n : ℕ}

def first (n : ℕ) : Fin (n+2-1) := ⟨0,by omega⟩

theorem exchange_zero (n : ℕ) :
    exchange (n := n+2) (first n) = Equiv.swap 0 (Fin.succ 0) := rfl

theorem exchange_succ (i : Fin (n+1)) (j : Fin (n+2)) :
    exchange (n := n+3) i.succ j.succ = (exchange (n := n+2) i j).succ :=
  ((Fin.succ_injective (n+2)).map_swap (lo (n := n+2) i) (hi (n := n+2) i) j).symm

theorem exchange_succ_zero (i : Fin (n+1)) :
    exchange (n := n+3) i.succ 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by intro e; have h := congrArg Fin.val e; change 0 = i.val+1 at h; omega) (by intro e; have h := congrArg Fin.val e; change 0 = i.val+1+1 at h; omega)

theorem step_succ (i : Fin (n+1)) (w : Word G (n+3)) :
    tail (step G i.succ w) = step G i (tail w) := by
  funext j
  simp only [tail,step_apply,exchange_succ]
  change (if j.succ = (lo (n := n+2) i).succ then _ else _) = _
  simp only [Fin.succ_inj]; rfl

theorem step_zero (w : Word G (n+2)) :
    tail (tail (step G (first n) w)) = tail (tail w) := by
  funext j
  simp only [tail, step_apply, exchange_zero]
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)),ite_eq_right (by exact Fin.succ_ne_zero _)]

def phaseAux (ω : G → G → G → kˣ) :
    {n : ℕ} → ℕ → Word G n → kˣ
  | 0, _, _ => 1
  | 1, 0, _ => 1
  | _+2, 0, w => factor ω (total (tail (tail w))) (tail w 0) (degree (w 0))
  | _+1, i+1, w => phaseAux ω i (tail w)

theorem send_generator_aux (u : Fiber (𝟙_ C) 1) (i : Fin (n+1))
    (x : Fin (n+2) → Label X) (w : Word G (n+2)) :
    send (crossing X (𝟙_ C) (n+2) i.val).hom (pack u x w) =
      shift (phaseAux ω i.val w) (pack u (x ∘ exchange i) (step G i w)) := by
  have base : ∀ (m : ℕ) (x : Fin (m+2) → Label X) (w : Word G (m+2)),
      send (crossing X (𝟙_ C) (m+2) 0).hom (pack u x w) =
        shift (phaseAux ω 0 w) (pack u (x ∘ exchange (first m)) (step G (first m) w)) := by
    intro m y v
    have l : tail (tail (y ∘ exchange (first m))) = tail (tail y) := by
      funext j
      simp only [tail, Function.comp_apply, exchange_zero]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h))]
    have h₀ : step G (first m) v 0 = advance (tail v 0) (degree (v 0)) := by
      rw [step_apply, ite_eq_left (show (0 : Fin (m+2)) = lo (first m) from rfl)]; rfl
    have h₁ : tail (step G (first m) v) 0 = v 0 := by
      rw [tail,step_apply,ite_eq_right (by exact Fin.succ_ne_zero _),exchange_zero,Equiv.swap_apply_right]
    simp only [crossing,pack]
    rw [l,step_zero,h₀,h₁,
      show tail (y ∘ exchange (first m)) 0 = y 0 by
        rw [tail, Function.comp_apply,exchange_zero,Equiv.swap_apply_right],
      Function.comp_apply,exchange_zero,Equiv.swap_apply_left,send_last,pack_degree]
    rfl
  induction n with
  | zero => have : i = 0 := (by omega); subst i; exact base _ x w
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact base _ x w
    | succ i =>
      have l : tail (x ∘ exchange i.succ) = tail x ∘ exchange i := by
        funext j
        simp only [tail, Function.comp_apply, exchange_succ]
      have a : step G i.succ w 0 = w 0 := by
        rw [step_apply,ite_eq_right (by exact (Fin.succ_ne_zero (lo (n := n+2) i)).symm),exchange_succ_zero]
      rw [pack.eq_2,pack.eq_2 (n := n+2),step_succ,l,a,Function.comp_apply,exchange_succ_zero]
      change send ((crossing X (𝟙_ C) (n+2) i.val).hom ▷ X) _ = _
      rw [send_right,ih,join_shift_left]; rfl


theorem send_generator (u : Fiber (𝟙_ C) 1) (i : Fin (n-1))
    (x : Fin n → Label X) (w : Word G n) :
    send (crossing X (𝟙_ C) n i.val).hom (pack u x w) =
      shift (phaseAux ω i.val w) (pack u (x ∘ exchange i) (step G i w)) := by
  have := i.isLt
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  exact send_generator_aux u i x w

end CatLib.TwistedBraid
