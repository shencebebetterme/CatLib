/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:12:58 +08:00
-/
module

import CatLib.TemperleyLieb.AdditiveCompletion

/-! # Positive-level tilting quotients and Jones–Wenzl labels -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory Limits
open CatLib.QuantumSL2 CatLib.SlTwo CatLib.TemperleyLieb

section Quantum
variable {k : Type} [Field k] {q : kˣ} {ℓ : ℕ} (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2))

example (a : Weight ℓ) : Simple (Weyl.simpleObject h a) := inferInstance

example (S : Tilting.Quotient q) [Simple S] :
    ∃! a, Nonempty (Weyl.simpleObject h a ≅ S) := Weyl.exhaustive h S

example : IsZero (Weyl.image h (ℓ+1) le_rfl) := Weyl.wall_isZero h

example (a : Weight ℓ) : QuantumSL2 q →ₐ[k] Matrix (Fin (a.val+1)) (Fin (a.val+1)) k :=
  Tilting.representation (Weyl.tilting h a.val (le_of_lt a.isLt)) (Weyl.not_self_inverse h)

include h in
example : letI := Weyl.tensorStable h; (Tilting.project q).Monoidal := by
  let := Weyl.tensorStable h
  infer_instance

example (pos : 0 < ℓ) (a b c : Weight ℓ) :
    letI := Weyl.tensorStable h
    Module.finrank k (Weyl.simpleObject h c ⟶ Weyl.simpleObject h a ⊗ Weyl.simpleObject h b) =
      fusion ℓ a b c := by
  let := Weyl.tensorStable h
  exact Weyl.multiplicity h pos a b c

example (h₁ : IsPrimitiveRoot ((q : k)^2) 3) :
    letI := Weyl.tensorStable (ℓ := 1) h₁
    Module.finrank k (Weyl.simpleObject (ℓ := 1) h₁ 0 ⟶
      Weyl.simpleObject (ℓ := 1) h₁ 1 ⊗ Weyl.simpleObject (ℓ := 1) h₁ 1) = 1 := by
  let := Weyl.tensorStable (ℓ := 1) h₁
  rw [Weyl.multiplicity _ (by decide)]
  decide

end Quantum

section Correspondence
variable {q : ℂˣ} {ℓ : ℕ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
local notation "δ" => loopValue ℓ
local notation "Q" => CategoryTheory.Quotient.functor (karoubiNegligibleRel ℂ δ)

example (a : Weight ℓ) :
    (tiltingFunctor h).obj ((Q).obj (jwKaroubi ℂ δ a.val)) ≅ Weyl.simpleObject h a :=
  tiltingIso h a

example (pos : 0 < ℓ) (s : ℂˣ)
    (hs : (s : ℂ)^2 = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2)))
    (X Y : Idempotents.Karoubi (TLCat ℂ δ)) :
    let h := primitive_of_square s hs
    letI := Weyl.tensorStable h
    let F := tiltingFunctor h
    F.obj ((Q).obj (karoubiTensor X Y)) ≅ F.obj ((Q).obj X) ⊗ F.obj ((Q).obj Y) := by
  letI := Weyl.tensorStable (primitive_of_square s hs)
  exact tiltingTensor _ pos X Y

example (a : Weight ℓ) : (Weyl.su2 h).functor.obj (Weyl.simpleObject h a) ≅ SU2.line ℓ a :=
  Weyl.lineIso h a

example (pos : 0 < ℓ) :
    letI := Weyl.tensorStable h
    curriedTensorPre (Weyl.su2 h).functor ≅ curriedTensorPost (Weyl.su2 h).functor := by
  letI := Weyl.tensorStable h
  exact Weyl.tensorComparison h pos

end Correspondence

#print axioms Weyl.decomposition
#print axioms Weyl.tensorComparison
#print axioms exists_tilting_realization

section Completion
variable {ℓ : ℕ} {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))

example : IsIdempotentComplete (Completion ℓ) := completion_idempotentComplete ℓ
example : Completion ℓ ≌ SU2 ℓ := su2Equivalence ℓ
example : Completion ℓ ≌ Tilting.Quotient q := tiltingEquivalence h
example : (tiltingEquivalence h).functor.Linear ℂ := inferInstance

example (pos : 0 < ℓ) :
    letI := Weyl.tensorStable h
    curriedTensorPre (tiltingEquivalence h).functor ≅
      curriedTensorPost (tiltingEquivalence h).functor := by
  letI := Weyl.tensorStable h
  exact tiltingEquivalenceTensor h pos

end Completion

#print axioms tiltingEquivalenceTensor
#print axioms su2EquivalenceTensor
