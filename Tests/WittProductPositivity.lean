/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:33:51 +08:00
-/
module

import CatLib.FusionCategory.Witt.ProductPositivity
import CatLib.FusionCategory.Witt.Product
import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # Pseudo-unitarity of the matrix Deligne product, including `Vec ⊠ Vec` -/

open CategoryTheory CatLib CatLib.Witt

private abbrev Positive (X : Model ℂ) := IsPseudoUnitary X.C

example (X Y : Model ℂ) (hx : IsPseudoUnitary X.C) (hy : IsPseudoUnitary Y.C) :
    Positive (X.tensor Y) :=
  (X.tensorProduct Y).pseudoUnitary hx hy

private theorem vec_positive : Positive (vec ℂ) := by
  let := (vec ℂ).fusion
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := (vec ℂ).C)
  let := Fintype.ofFinite (SimpleClass (vec ℂ).C)
  apply IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
  refine ⟨1, ?_⟩
  rw [Int.cast_one]
  exact FiniteVectorSpaces.fusionGlobalFPDim_eq_one ℂ

example : Positive ((vec ℂ).tensor (vec ℂ)) :=
  ((vec ℂ).tensorProduct (vec ℂ)).pseudoUnitary vec_positive vec_positive

#print axioms CatLib.FusionCenter.squaredNormOfIso_map
#print axioms CatLib.FusionCenter.squaredNormOfIso_tensor
#print axioms CatLib.Witt.Product.categoricalDimOfIso_mul
#print axioms CatLib.Witt.Product.pseudoUnitary
