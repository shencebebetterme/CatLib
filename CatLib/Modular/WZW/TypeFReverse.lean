/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:18:20 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFVector
public import CatLib.Modular.WZW.NegationDual

/-! # Reversing an F₄ vector step -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => DynkinType.F₄
local notation "V" => Weight.integrableModule (vector hk)

theorem vector_self_dual : Nonempty ((V)ᘁ ≅ (V)) := by
  apply Weight.selfDual_of_negation
  intro i
  apply (vector_degree_iff hk _).mpr
  rcases vector_support hk i with e|⟨⟨s,j⟩,e⟩
  · exact Or.inl (by rw [e,neg_zero])
  · exact Or.inr ⟨(!s,j),by rw [e]; cases s <;> simp [step]⟩

theorem reverse_vector (a c : Weight (T) k)
    (hr : Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V)))) :
    ∃ f : a.integrableModule ⟶ c.integrableModule ⊗ (V), f ≠ 0 :=
  Weight.reverse_retract a c _ _ (vector_self_dual hk) hr

end CatLib.WZW.TypeF
