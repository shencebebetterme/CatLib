/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:04:37 +08:00
-/
import CatLib.Modular.WZW.FirstWallSteps
import CatLib.Models.WZW.QuantumSingleton

/-! # The first wall removes every remaining tensor test in types A and C -/

open CatLib CatLib.WZW
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ} (hk : 1 ≤ k)

example (hn : 1 ≤ n) (hw : ∀ a : Weight (.A n hn) k, a.HasAlcoveCharacter)
    (hf : (DynkinType.A n hn).FirstWallCharacters k hk) : Model (.A n hn) k :=
  Model.ofAlcove _ k hw (((DynkinType.A n hn).longestAction k).tensorClosed_A hk hw hf.vanishing)

example (hn : 2 ≤ n) (hw : ∀ a : Weight (.C n hn) k, a.HasAlcoveCharacter)
    (hf : (DynkinType.C n hn).FirstWallCharacters k hk) : Model (.C n hn) k :=
  Model.ofAlcove _ k hw (((DynkinType.C n hn).longestAction k).tensorClosed_C hk hw hf.vanishing)

example (hn : 1 ≤ n) (hz : (DynkinType.A n hn).FirstWallVanishing k hk) :
    ((DynkinType.A n hn).longestAction k).SurvivingClosed :=
  ((DynkinType.A n hn).longestAction k).survivingClosed_A hk hz

example (hn : 2 ≤ n) (hz : (DynkinType.C n hn).FirstWallVanishing k hk) :
    ((DynkinType.C n hn).longestAction k).SurvivingClosed :=
  ((DynkinType.C n hn).longestAction k).survivingClosed_C hk hz

#print axioms DynkinType.FirstWallCharacters.vanishing
#print axioms DynkinType.LongestAction.firstWall_zero
#print axioms DynkinType.LongestAction.tensorClosed_iff_beyond_wall
#print axioms DynkinType.LongestAction.survivingClosed_iff_beyond_wall
#print axioms DynkinType.LongestAction.tensorClosed_A
#print axioms DynkinType.LongestAction.tensorClosed_C
#print axioms DynkinType.LongestAction.survivingClosed_A
#print axioms DynkinType.LongestAction.survivingClosed_C
