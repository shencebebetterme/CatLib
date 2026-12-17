/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:56:21 +08:00
-/
import CatLib.CategoryTheory.Abelian.FiniteEilenbergWatts

/-! # EGNO 1.8.10 for noncommutative finite-dimensional algebras -/

open CategoryTheory Limits CatLib CatLib.FiniteEilenbergWatts

universe u v
variable (k : Type*) [Field k] {A : Type u} {B : Type v}
    [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    [FiniteDimensional k A] [FiniteDimensional k B]
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{v} B) [F.Additive]

-- No Noetherian or commutativity assumptions are required from the caller.
example (h : ∀ (X : FGModuleCat A) (t : k), F.map (scalar k X t) = scalar k (F.obj X) t) :
    letI := IsNoetherianRing.of_finite k A
    letI := IsNoetherianRing.of_finite k B
    TensorRepresentable F k ↔ PreservesFiniteColimits F := by
  let := IsNoetherianRing.of_finite k A
  let := IsNoetherianRing.of_finite k B
  exact tensorRepresentable_iff F k (h (regular A))

#print axioms GeneratesByFiniteSums
#print axioms TensorPresentation.existsUnique_desc
#print axioms TensorPresentation.nonempty_iff
#print axioms regular_projective
#print axioms regular_generates
#print axioms balance
#print axioms naturality
#print axioms universal
#print axioms presentation_iff
#print axioms tensorRepresentable_iff
