/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:30:59 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Basic
public import CatLib.FusionCategory.FSymbol.Hexagon

/-! # Hexagon equations on admissible paths -/

@[expose] public section
namespace FSymbol

/-- Off the two external paths the middle associator vanishes, and every
summand on the other side vanishes by support of one of its two associators.
Thus a hexagon need only be checked on those paths. -/
theorem HexagonForward.of_admissible {S k : Type*} [Fintype S] [CommSemiring k]
    {N : S → S → S → Prop} {F : S → S → S → S → S → S → k} {R : S → S → S → k}
    (hs : Supported N F) (hn : ∀ a b c, N a b c → N b a c)
    (h : ∀ s t u v x z, N s t x → N x u v → N s u z → N t z v →
      ∑ y, F s t u v x y * R s y v * F t u s v y z = R s t x * F t s u v x z * R s u z) :
    HexagonForward F R := by
  intro s t u v x z
  by_cases hc : N s t x ∧ N x u v ∧ N s u z ∧ N t z v
  · exact h _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  rw [hs.eq_zero (s := t) (t := s) (u := u) (v := v) (x := x) (y := z)
    (fun hc' => hc ⟨hn _ _ _ hc'.1,hc'.2⟩),mul_zero,zero_mul]
  apply Finset.sum_eq_zero
  intro y _
  by_contra hne
  have hl := hs _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have hr := hs _ _ _ _ _ _ (right_ne_zero_of_mul hne)
  exact hc ⟨hl.1,hl.2.1,hn _ _ _ hr.2.2.1,hr.2.2.2⟩

end FSymbol
