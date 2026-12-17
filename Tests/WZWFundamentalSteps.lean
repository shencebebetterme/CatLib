/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:51:30 +08:00
-/
import CatLib.Modular.WZW.FundamentalSteps
import CatLib.Models.WZW.QuantumSingleton

/-! # Fundamental tensor steps above the level bound -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] DynkinType.LongestAction.projectedTensorCategory

variable (t : DynkinType) (k : ℕ) (hw : ∀ a : Weight t k, a.HasAlcoveCharacter)
local notation "h" => t.longestAction k

example : Weight.AdditiveGenerators (t.fundamental k) := Weight.fundamental_generates t k
example : (h).Generates hw (t.fundamental k) := (h).fundamental_generates hw
example (a b c : Weight t k) (eq : a.val + b.val = c.val) :
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule)) :=
  a.retract_sum b c eq

example (steps : ∀ (i : t.AllowedNode k) (a : Weight t k),
    k < t.comark i.val + t.level a.val →
    simpleSupport ((h).support hw)
      ((h).projectedAlcove hw (t.fundamental k i) ⊗ (h).projectedAlcove hw a)) : Model t k :=
  Model.ofAlcove t k hw (((h).tensorClosed_iff_fundamental hw).mpr steps)

#print axioms simpleSupport.tensor_of_generators
#print axioms Weight.fundamental_generates
#print axioms Weight.retract_sum
#print axioms DynkinType.LongestAction.tensorClosed_of_generators
#print axioms DynkinType.LongestAction.tensorClosed_iff_fundamental
