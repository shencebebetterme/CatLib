/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:40:31 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.NormalBasis
public import CatLib.Models.TambaraYamagami.ExchangeRecovery
public import CatLib.FusionCategory.FSymbol.BraidingOfSymbols

/-! # All braidings on a fixed Tambara–Yamagami category

The parameter bijection is for actual braidings before quotienting by
tensor autoequivalences. The category may be an arbitrary realization
of the fusion rules. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory FSymbol
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {C : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]

namespace NormalBasis
variable (P : NormalBasis A C)

/-- An arbitrary braiding has one set of exchange parameters. -/
theorem existsUnique_parameter (b : BraidedCategory C) :
    ∃! p : BraidingParameter P.χ P.τ, P.basis.crossings b = p.exchange := by
  apply existsUnique_exchange (R':=P.basis.rSymbolInv)
  · rw [← P.associator]
    exact P.basis.rSymbol_hexagon
  · rw [← P.associator]
    exact P.basis.rSymbolInv_hexagon
  · exact P.basis.isInverseBraiding
  · exact fun _ _ _ h => P.basis.rSymbol_eq_zero h

/-- Every valid exchange determines exactly one actual braiding on C. -/
theorem existsUnique_braiding (p : BraidingParameter P.χ P.τ) :
    ∃! b : BraidedCategory C, P.basis.crossings b = p.exchange := by
  apply P.basis.existsUnique_braiding P.unital P.generates allowed_symm p.inverse_exchange
  · rw [P.associator]
    exact p.hexagon
  · rw [P.associator]
    exact p.reverse.hexagon
  · exact fun _ _ _ h => p.exchange_zero h

/-- Siehler's parameters classify braidings on the specified tensor category. -/
def braidingEquiv : BraidedCategory C ≃ BraidingParameter P.χ P.τ where
  toFun b := (P.existsUnique_parameter b).choose
  invFun p := (P.existsUnique_braiding p).choose
  left_inv b := (P.existsUnique_braiding _).unique
    (P.existsUnique_braiding _).choose_spec.1 (P.existsUnique_parameter b).choose_spec.1
  right_inv p := (P.existsUnique_parameter _).unique
    (P.existsUnique_parameter _).choose_spec.1 (P.existsUnique_braiding p).choose_spec.1

theorem crossings (b : BraidedCategory C) :
    P.basis.crossings b = (P.braidingEquiv b).exchange :=
  (P.existsUnique_parameter b).choose_spec.1

theorem realize (p : BraidingParameter P.χ P.τ) :
    P.basis.crossings (P.braidingEquiv.symm p) = p.exchange :=
  (P.existsUnique_braiding p).choose_spec.1

include P in
theorem braidable_iff : Nonempty (BraidedCategory C) ↔ ∀ a : A, a+a=0 :=
  P.braidingEquiv.nonempty_congr.trans BraidingParameter.nonempty_iff

include P in
theorem card_braidings (h : ∀ a : A, a+a=0) :
    Nat.card (BraidedCategory C) = Fintype.card A * 2 :=
  (Nat.card_congr P.braidingEquiv).trans (BraidingParameter.card h)

end NormalBasis

section Arbitrary
variable (e : Label A ≃ SimpleClass C)
    (hm : ∀ a b c, fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep = fusion a b c)
include e hm

/-- An arbitrary categorification of these rules admits a braiding precisely
when every element of the grading group has order dividing two. -/
theorem braidable_iff : Nonempty (BraidedCategory C) ↔ ∀ a : A, a+a=0 :=
  (NormalBasis.of_labels e hm).choose.braidable_iff

theorem card_braidings :
    Nat.card (BraidedCategory C) = if ∀ a : A, a+a=0 then Fintype.card A * 2 else 0 := by
  split
  · exact (NormalBasis.of_labels e hm).choose.card_braidings (by assumption)
  · rename_i h
    have := not_nonempty_iff.mp (mt (braidable_iff e hm).mp h)
    simp

end Arbitrary
end CatLib.TambaraYamagami
