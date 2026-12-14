import CatLib.Modular.WZW.TypeE8Simple

open CatLib.WZW.TypeE8

example : determinant 2 = 1 := by norm_num [determinant]

#print axioms graph_simple
#print axioms adjointIso
#print axioms zero_raise
#print axioms determinant_ne
