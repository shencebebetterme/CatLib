/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:40:54 +08:00
-/
import CatLib.Models.WZW.OddOrthogonal.IsingRoots

open CatLib CatLib.Witt

example : Set.Infinite {x : WittGroup ℂ | 2 • x = 0} := by
  have h := infinite_roots_mod_pointed ((isingSubgroup ℂ).zero_mem)
  exact fun fin => h (fin.image _)

#print axioms CatLib.Witt.infinite_roots_of_ising
