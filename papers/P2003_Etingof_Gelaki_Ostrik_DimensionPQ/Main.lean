/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwoPrimeNonintegral

/-! # Classification of fusion categories of dimension pq

Pavel Etingof, Shlomo Gelaki and Viktor Ostrik (2003). [Source](https://arxiv.org/abs/math/0304194)

For p < q, a nonintegral simple forces p = 2, a pointed neutral component and just one simple of dimension √q outside it.

[Paper 55 · scope and proofs](../../docs/papers/Classification.md#p55)
-/

open CatLib

-- Theorem 3.1, grading and dimension conclusions. A nonintegral
-- simple forces a faithful binary grading with a pointed neutral part.
#check IsWeaklyIntegralFusion.exists_binary_grading
#check FusionGrading.nonintegral_two_prime
