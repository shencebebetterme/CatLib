/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:38:55 +08:00
-/
import CatLib.FusionCategory.ModularExtension.Sixteen.KitaevIndices

/-! # The eight Ising solutions and their marked categorical realizations -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.TensorCategory.Sixteen
open CatLib.TensorCategory.Sixteen.Kitaev FSymbol

noncomputable section
local notation "N" => (TambaraYamagami.fusion (A := Multiplicative (ZMod 2)))

example : solutions.ncard = 8 := card_solutions

example (κ : ℂ) (hκ : κ ^ 2 = 1) (R R' : RSymbols)
    (h : HexagonForward (associator κ) R) (h' : HexagonForward (associator κ) R')
    (inv : IsInverseBraiding N R R') :
    ∃ θ α : ℂ, (θ,α,κ) ∈ solutions ∧ ∀ a b c, N a b c → R a b c = exchange θ α κ a b c := by
  obtain ⟨θ, α, _, a, t, e⟩ := complete hκ h h' inv
  exact ⟨θ, α, mem_iff.mpr ⟨a,hκ,t⟩, e⟩

example (θ α κ : ℂ) (h : (θ, α, κ) ∈ solutions) :
    ‖θ‖ = 1 ∧ θ ^ 8 = -1 ∧
    ∃ n : ℤ, Odd n ∧ θ = Complex.exp (Complex.I * Real.pi * n / 8) ∧
      α = (-1) ^ ((n - 1) / 2) ∧ κ = (-1) ^ ((n ^ 2 - 1) / 8) := by
  obtain ⟨n,o,e⟩ := exists_odd h
  rw [triple, phase_eq, Prod.mk.injEq, Prod.mk.injEq] at e
  exact ⟨norm_phase h, (phase_data h).1, n, o, e⟩

example (n m : ℤ) (o : Odd n) (p : Odd m) :
    triple n = triple m ↔ n ≡ m [ZMOD 16] := triple_eq_iff o p

example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] {ι : SVec ℂ ⥤ C} [ι.Braided] (h : IsMinimalExtension ι)
    {r : RibbonStructure C} (hr : FusionCenter.PositiveRibbon r) (n : ℤ) (o : Odd n)
    (e : FusionCenter.multiplicativeCentralCharge r = phase n) :
    IsStandard N (associator ((triple n).2.2))
      (exchange (triple n).1 (triple n).2.1 (triple n).2.2) (some 1) isingFermion ι :=
  isStandard_of_charge h hr o e
