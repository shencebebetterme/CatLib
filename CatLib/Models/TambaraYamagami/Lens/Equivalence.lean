/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:44:29 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.StateSums
public import CatLib.Models.TambaraYamagami.EquivalenceCriterion

/-! # Recovery of a linear tensor equivalence from lens data -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    {χ : A → A → ℂˣ} {ψ : B → B → ℂˣ} {τ σ : ℂ}
    [IsParameterPair χ τ] [IsParameterPair ψ σ]

theorem Agree.equivalence [DecidableEq A] [DecidableEq B] (h : Agree χ ψ τ σ)
    (ho : Odd (Fintype.card A)) :
    ∃ E : Category χ τ ≌ Category ψ σ, Nonempty E.functor.Monoidal ∧ E.functor.Linear ℂ :=
  equivalent_iff.mpr ⟨(h.odd_order ho).1.symm,(h.odd_order ho).2⟩

theorem Presentation.equivalence {M I J : Type*} [LinearOrder A] [LinearOrder B]
    [Fintype I] [Fintype J] {lens : ℕ → M} {V W : M → ℂ}
    (P : Presentation χ τ lens V I) (Q : Presentation ψ σ lens W J)
    (eq : ∀ X, V X = W X) (ho : Odd (Fintype.card A)) :
    ∃ E : Category χ τ ≌ Category ψ σ, Nonempty E.functor.Monoidal ∧ E.functor.Linear ℂ :=
  (P.agree Q eq).equivalence ho

end CatLib.TambaraYamagami.Lens
