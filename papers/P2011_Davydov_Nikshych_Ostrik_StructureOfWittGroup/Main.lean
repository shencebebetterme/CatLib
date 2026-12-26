/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.WeakGeneration

/-! # On the structure of the Witt group of braided fusion categories

Alexei Davydov, Dmitri Nikshych and Victor Ostrik (2011). [Source](https://arxiv.org/abs/1109.5558v1)

Construct the homomorphism by adjoining sVec and identify its kernel over ℂ.

[Paper 21 · scope and proofs](../../docs/papers/Morita.md#p21)
-/

open CatLib

-- Proposition 5.13. Passing to `C ⊠ sVec` is additive on Witt classes.
-- Minimal extensions determine the image and give classes in the kernel.
#check SuperWitt.baseChange
#check SuperWitt.baseChange_classOf
#check SuperWitt.baseChange_of_minimalExtension
#check SuperWitt.baseChange_eq_zero_of_fpDim_four

-- Proposition 5.14 over ℂ, followed by the quotient and the description of each fiber.
#check Fermionic.isingSubgroup_eq
#check Fermionic.kernel_eq_isingSubgroup
#check SuperWitt.isingEquiv_one
#check SuperWitt.quotientEquiv_mk
#check SuperWitt.baseChange_eq_iff
#check SuperWitt.baseChange_eq_classOf_iff
