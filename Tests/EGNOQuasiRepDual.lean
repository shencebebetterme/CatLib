/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:47:55 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.Dual

/-! EGNO §5.13, p. 113. Left duals require no inverse antipode. -/

open CategoryTheory MonoidalCategory CatLib CatLib.QuasiBialgebra
open scoped TensorProduct

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
  {Q : QuasiBialgebra k H} (s : QuasiAntipode Q) (X : FiniteModuleRep k H)

example (a : H) (φ : Module.Dual k X.V) (x : X.V) :
    (show Module.Dual k X.V from (s.dual X).ρ a φ) x = φ (X.ρ (unopAntipode s.S a) x) :=
  s.dual_ρ_apply X a φ x

example (φ : Module.Dual k X.V) (x : X.V) :
    letI := Q.monoidalCategory
    letI := s.rightRigidCategory
    (ε_ X (Xᘁ)).hom.hom (φ ⊗ₜ[k] x) = φ (X.ρ s.α x) :=
  s.dualEvaluation_apply X φ x

example (r : k) :
    letI := Q.monoidalCategory
    letI := s.rightRigidCategory
    (η_ X (Xᘁ)).hom.hom r = (X.ρ s.β).rTensor (Module.Dual k X.V) (coevaluation k X.V r) :=
  s.dualCoevaluation_apply X r

example (hS : Function.Bijective s.S) :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := s.rigidCategory hS
    IsTensorCategory k (FiniteModuleRep k H) :=
  s.isTensorCategory hS

#print axioms CatLib.QuasiAntipode.dual_ρ_apply
#print axioms CatLib.QuasiAntipode.dualEvaluation_comm
#print axioms CatLib.QuasiAntipode.dualCoevaluation_comm
#print axioms CatLib.QuasiAntipode.evaluation_coevaluation
#print axioms CatLib.QuasiAntipode.coevaluation_evaluation
#print axioms CatLib.QuasiAntipode.exactPairing
#print axioms CatLib.QuasiAntipode.rightRigidCategory
#print axioms CatLib.QuasiAntipode.bidualIso
#print axioms CatLib.QuasiAntipode.rigidCategory
#print axioms CatLib.QuasiAntipode.isTensorCategory
