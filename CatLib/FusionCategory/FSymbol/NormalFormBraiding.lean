/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:49:45 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.NormalForm
public import CatLib.FusionCategory.FSymbol.Restrict

/-! # Applying the two hexagon equations in a normal form

A statement about all solutions with the prescribed associator
applies to the crossing coefficients of every braiding on the category.
-/

@[expose] public section
noncomputable section
open CategoryTheory CatLib
set_option backward.isDefEq.respectTransparency false

namespace FSymbol.NormalForm
variable {k S I : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {e : S} {family : I → S → S → S → S → S → S → k}
    {C : Type*} [Category* C] [FusionCategory k C]
    (P : NormalForm k N e family C)

/-- Apply a consequence of the two hexagon equations in a normalized basis. -/
theorem crossing_rule [∀ a b c, Decidable (N a b c)] [BraidedCategory C]
    {F : S → S → S → S → S → S → k} (assoc : family P.parameter = F)
    (property : (S → S → S → k) → Prop)
    (rule : ∀ {R T}, HexagonForward F R → HexagonForward F T → IsInverseBraiding N R T →
      (∀ a b c, ¬ N a b c → R a b c = 0) → (∀ a, R e a a = 1) → (∀ a, R a e a = 1) →
        property R) : property P.basis.rSymbol := by
  have h := P.basis.rSymbol_hexagon
  have g := P.basis.rSymbolInv_hexagon
  rw [P.assoc,assoc] at h g
  exact rule h g P.basis.isInverseBraiding (fun _ _ _ n => P.basis.rSymbol_eq_zero n)
    P.unital.rSymbol_left P.unital.rSymbol_right

end FSymbol.NormalForm
