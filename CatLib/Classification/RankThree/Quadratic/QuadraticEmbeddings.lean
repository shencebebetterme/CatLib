/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Quadratic.QuadraticField
public import CatLib.NumberTheory.QuadraticEmbeddings
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Integral traces and norms of the two quadratic embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
export CatLib.QuadraticCharacter (quadratic_embedding_pair quadratic_trace_norm_integers)

end CatLib.RankThree
