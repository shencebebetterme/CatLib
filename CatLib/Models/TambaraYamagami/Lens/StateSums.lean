/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:44:18 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.PrimeComponents
public import CatLib.Models.TambaraYamagami.Lens.CenterData

/-! # Reconstruction for invariants with the center surgery presentation -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter
open scoped Classical ComplexConjugate
attribute [local instance] Bicharacter.refinementCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ) (τ σ : ℂ)
    [IsParameterPair χ τ] [IsParameterPair ψ σ]
local notation "N" => (Fintype.card A : ℂ)

/-- The two external inputs quoted in §1.2–1.3, restricted to the data
used in the paper. The index type may be the simple classes of the center. -/
structure Presentation [LinearOrder A] {M : Type*} (lens : ℕ → M) (V : M → ℂ)
    (I : Type*) [Fintype I] where
  dim : I → ℂ
  twist : I → ℂ
  center : CenterData χ τ dim twist
  surgery : ∀ j, V (lens j) = (∑ i, dim i ^ 2 * twist i ^ j) / (2*(N))^2

namespace Presentation

variable {M I J : Type*} [LinearOrder A] [LinearOrder B] [Fintype I] [Fintype J]
    {χ ψ τ σ} {lens : ℕ → M} {V W : M → ℂ}
    (P : Presentation χ τ lens V I) (Q : Presentation ψ σ lens W J)

include P in
theorem formula (j : ℕ) : V (lens j) = value χ τ j := by
  rw [P.surgery,P.center.sum,value]

include P in
theorem odd_formula {j : ℕ} (hj : Odd j) :
    V (lens j) = torsion A j / (2*(N)) := by rw [P.formula,odd χ τ hj]

include P in
theorem even_formula (j : ℕ) :
    V (lens (2*j)) = (torsion A (2*j) + spectrum χ τ j) / (2*(N)) := by
  rw [P.formula,even]

include P Q

theorem agree (eq : ∀ X, V X = W X) : Agree χ ψ τ σ :=
  fun j => (P.formula j).symm.trans ((eq _).trans (Q.formula j))

/-- Theorem 0.1. For equal orders equality of τ is equality of signs. -/
theorem reconstruction (eq : ∀ X, V X = W X) :
    Fintype.card A = Fintype.card B ∧
    ((¬∃ k : ℕ, 0 < k ∧ Fintype.card A = 4^k) → τ = σ) ∧
    ∀ p : ℕ, p.Prime → Odd p →
      Isometric (Bicharacter.restrict χ (primary A p)) (Bicharacter.restrict ψ (primary B p)) :=
  let h := P.agree Q eq
  ⟨h.card,h.sign,fun _ hp ho => h.odd_primary hp ho⟩

theorem odd_order (eq : ∀ X, V X = W X) (ho : Odd (Fintype.card A)) :
    τ = σ ∧ Isometric χ ψ := (P.agree Q eq).odd_order ho

end Presentation

end CatLib.TambaraYamagami.Lens
