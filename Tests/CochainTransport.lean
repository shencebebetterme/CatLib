/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:21:08 +08:00
-/
import CatLib.CategoryTheory.Homological.CochainTransport
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Transport of cochain complexes of modules -/

noncomputable section
open CategoryTheory CatLib
universe v

variable {k : Type*} [CommRing k] {U V : ℕ → ModuleCat.{v} k}
  (d : ∀ n, U n ⟶ U (n + 1)) (sq : ∀ n, d n ≫ d (n + 1) = 0) (e : ∀ n, U n ≅ V n)

example (n : ℕ) :
    CochainTransport.differential d e n = (e n).inv ≫ d n ≫ (e (n + 1)).hom := rfl

example : CochainComplex.of U d sq ≅ CochainTransport.complex d sq e :=
  CochainTransport.iso d sq e

example (n : ℕ) : (CochainTransport.iso d sq e).hom.f n = (e n).hom := by simp

example (n : ℕ) :
    (CochainComplex.of U d sq).homology n ≅ (CochainTransport.complex d sq e).homology n :=
  CochainTransport.homologyIso d sq e n

#print axioms CochainTransport.differential_sq
#print axioms CochainTransport.iso
#print axioms CochainTransport.homologyIso
