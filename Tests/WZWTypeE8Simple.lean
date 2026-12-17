/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:53:06 +08:00
-/
import CatLib.Modular.WZW.TypeE8Simple

open CatLib.WZW.TypeE8

example : determinant 2 = 1 := by norm_num [determinant]

#print axioms graph_simple
#print axioms adjointIso
#print axioms zero_raise
#print axioms determinant_ne
