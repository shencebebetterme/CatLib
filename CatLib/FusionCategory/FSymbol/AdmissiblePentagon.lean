/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:50:30 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Basic
public import CatLib.TensorCategory.Recoupling.SupportedPentagon

/-! # Checking the pentagon on admissible paths in a multiplicity-free table -/

@[expose] public section
namespace FSymbol

/-- For coefficients extended by zero, the finite computation of the pentagon
can be restricted to pairs of paths through the tensor product. -/
theorem Supported.pentagon_of_admissible {S k : Type*} [Fintype S] [CommSemiring k]
    {N : S → S → S → Prop} {F : CatLib.Recoupling.FSymbol S k} (s : Supported N F)
    (check : ∀ a b c d e x p q t, N a b x → N x c p → N p d e → N c d q → N b q t →
      N a t e → F x c d e p q * F a b q e x t =
        ∑ y, F a b c p x y * F a y d e p t * F b c d t y q) :
    Pentagon F := by
  classical
  let m := fun a b c => if N a b c then 1 else 0
  have nz (a b c) : m a b c ≠ 0 ↔ N a b c := by simp [m]
  have h : CatLib.Recoupling.SatisfiesPentagon m F := by
    simpa only [CatLib.Recoupling.SatisfiesPentagon, nz] using check
  intro a b c d e x p q t
  symm
  apply h.unrestricted _ a b c d e x p q t
  intro i j k l u v hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s _ _ _ _ _ _ hn
  simp only [nz, h₁,h₂,h₃,h₄,and_self]

end FSymbol
