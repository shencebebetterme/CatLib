/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Bimod.Biproducts
public import Canon.Lemmas.Bimod.Free
public import Canon.Lemmas.Bimod.Idempotents
public import Canon.Lemmas.Bimod.Regular
public import Canon.Lemmas.Bimod.Trivial
public import Canon.Lemmas.Bimod.UnitEnd
public import Canon.Lemmas.DrinfeldCenter.Factorization
public import Canon.Lemmas.TensorCat.SemisimpleExact
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

@[expose] public section
/-! # Bimodules over a separable algebra as a dual category -/

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v u v₁ u₁ v₂ u₂

/-! ## Bimodules over separable algebras of a multifusion category -/

section BimodSemisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A B : Mon C}

/-- Bimodules over two separable algebras of a multifusion category form a finite abelian
category. -/
theorem Bimod.isFiniteAbelian_of_isSeparableAlgebra (hA : IsSeparableAlgebra A.X)
    (hB : IsSeparableAlgebra B.X) : IsFiniteAbelian k (Bimod A B) := by
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have : HasFiniteBiproducts (Bimod A B) := Bimod.hasFiniteBiproducts
  have : IsIdempotentComplete (Bimod A B) := Bimod.isIdempotentComplete
  have hfin : ∀ M N : Bimod A B, Module.Finite k (M ⟶ N) := fun M N =>
    haveI : Module.Finite k (M.X ⟶ N.X) := IsLocallyFinite.finite_hom _ _
    Bimod.finite_hom k M N
  obtain ⟨n, G, hG⟩ := Bimod.exists_generators k A B
  exact SemisimpleAbelian.isFiniteAbelian_of_regular k
    (fun f => Bimod.exists_comp_comp_eq hA hB
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f) hfin G hG

include k in
/-- Bimodules over two separable algebras of a multifusion category form a semisimple
category. -/
theorem Bimod.isSemisimple_of_isSeparableAlgebra (hA : IsSeparableAlgebra A.X)
    (hB : IsSeparableAlgebra B.X) : IsSemisimple (Bimod A B) := by
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have : IsIdempotentComplete (Bimod A B) := Bimod.isIdempotentComplete
  have hfin : ∀ M : Bimod A B, Module.Finite k (M ⟶ M) := fun M =>
    haveI : Module.Finite k (M.X ⟶ M.X) := IsLocallyFinite.finite_hom _ _
    Bimod.finite_hom k M M
  exact SemisimpleAbelian.isSemisimple_of_regular k
    (fun f => Bimod.exists_comp_comp_eq hA hB
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f) hfin

end BimodSemisimple

end TensorCat
