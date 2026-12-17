/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleFusion
public import CatLib.Models.GradedVec.Twist.DoubleRepresentationGroup
public import CatLib.Models.GradedVec.Twist.DoubleSimpleClasses

/-! # The twisted Drinfeld double of a finite group via gerbes and finite groupoids

Simon Willerton (2005). [Source](https://arxiv.org/abs/math/0503266v1)

Use projective representations of centralizers to classify the simple modules of a twisted double.

[Paper 59 · scope and proofs](../../docs/papers/Symmetry.md#p59)
-/

open CatLib

-- Theorem 19. The representation group splits over conjugacy classes.
-- Its basis consists of inductions from projective centralizer simples.
#check TwistedDouble.simpleClassification
#check TwistedDouble.fpDim_simpleModule
#check TwistedDouble.representationGroup
#check TwistedDouble.representationGroup_simple
