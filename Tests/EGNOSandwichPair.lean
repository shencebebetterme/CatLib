/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:40:56 +08:00
-/
module

import CatLib.TensorCategory.Module.SandwichPair

open CatLib.InternalHochschild

#check pureSandwich
#check pureSandwich_leftLinear
#check pureSandwich_rightLinear
#check pureSandwich_δ_app
#check pureSandwich_ε_app

#print axioms pureSandwichMonoidal
#print axioms pureSandwich_δ_app
#print axioms pureSandwich_ε_app
