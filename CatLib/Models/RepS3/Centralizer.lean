/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:08:04 +08:00
-/
module

public import CatLib.Models.RepS3.Braidings
public import CatLib.FusionCategory.FSymbol.Balancing
public import CatLib.Modular.MugerCriterion

/-! # The Müger center for each S₃ braiding

The sign is always transparent. The plane is transparent exactly at the
trivial exchange phase, which singles out the symmetric representative.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory MonoidalCategory FSymbol Symbols
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Eigenvalues of the monodromy. -/
theorem Symbols.exchange_product (r : Phase) {a b c : Fin 3} (h : N a b c) :
    exchange r a b c * exchange r b a c =
      if a = 2 ∧ b = 2 then (if c = 2 then (r : ℂ) ^ 2 else (r : ℂ)) else 1 := by
  have p : ∀ i j k, N i j k → (crossing i j k).mul (crossing j i k) =
      if i = 2 ∧ j = 2 then (if k = 2 then ⟨1,2⟩ else ⟨1,1⟩) else ⟨1,0⟩ := by
    decide +kernel
  rw [exchange,exchange,← Term.eval_mul r.property,p _ _ _ h]
  split_ifs <;> simp [Term.eval]

namespace Marking
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] (Q : Marking C)

theorem monodromy {a b c : Fin 3} (h : N a b c) :
    Q.presentation.basis.rSymbol a b c * Q.presentation.basis.rSymbol b a c =
      if a = 2 ∧ b = 2 then
        (if c = 2 then (Q.exchangeParameter : ℂ) ^ 2 else (Q.exchangeParameter : ℂ)) else 1 := by
  rw [Q.presentation.crossings]
  exact exchange_product Q.exchangeParameter h

/-- Complete list of transparent simples. -/
theorem transparent_iff (a : Fin 3) :
    braidedCentralizer (⊤ : ObjectProperty C) (Q.labels a).rep ↔
      a ≠ 2 ∨ Q.exchangeParameter = trivial := by
  rw [← Q.objects, Q.presentation.basis.transparent_iff Q.presentation.generates]
  constructor
  · intro h
    by_cases e : a = 2
    · subst a
      have p : N 2 2 0 := by decide
      have v := h 2 0 p
      rw [Q.monodromy p] at v
      exact .inr (Subtype.ext (by simpa [trivial] using v))
    · exact .inl e
  · intro h b c p
    rw [Q.monodromy p]
    rcases h with e|e
    · simp [e]
    · simp [e,trivial]

theorem symmetric_iff :
    (∀ X Y : C, Centralizes X Y) ↔ Q.exchangeParameter = trivial := by
  constructor
  · intro h
    exact ((Q.transparent_iff 2).mp (fun Y _ => h _ Y)).resolve_left (not_not.mpr rfl)
  · intro e X Y
    have t : braidedCentralizer (⊤ : ObjectProperty C) X := by
      apply (Q.presentation.basis.centralizes_all_iff Q.presentation.generates X).mpr
      intro s
      rw [Q.objects]
      exact ((Q.transparent_iff s).mpr (.inr e) X True.intro).symm
    exact t _ True.intro

theorem sign_transparent :
    braidedCentralizer (⊤ : ObjectProperty C) (Q.labels 1).rep :=
  (Q.transparent_iff 1).mpr (.inl (by decide))

include Q in
theorem degenerate : ¬ IsMugerNondegenerate C := by
  intro h
  have e := unitClass_of_isSumOfTensorUnits ℂ _ (le_of_eq h _ Q.sign_transparent)
  have u : Q.labels 0 = fusionUnitClass ℂ := Q.indices_unit
  exact (by decide : (1 : Fin 3) ≠ 0) (Q.labels.injective (e.trans u.symm))

end Marking

theorem symmetric_iff (r : Phase) :
    (∀ X Y : BraidedModel r, Centralizes X Y) ↔ r = trivial := by
  rw [(braidedMarking r).symmetric_iff,exchangeParameter_braidedMarking]

/-- The symmetric structure on the model with both parameters trivial. -/
@[instance_reducible] def symmetric : SymmetricCategory (BraidedModel trivial) where
  symmetry := (symmetric_iff trivial).mpr rfl

end CatLib.RepS3
