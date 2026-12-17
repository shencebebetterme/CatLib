/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:53:43 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.Antipode

/-! EGNO (5.27)–(5.28) and existence of a quasi-antipode from one-sided duals. -/

open CategoryTheory CatLib CatLib.FiberEnd

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] [MonoidalPreadditive C] [RingCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F) (hJ : J.IsNormalized)

example [RightRigidCategory C] : Nonempty (QuasiAntipode (quasiBialgebra k F J hJ)) :=
  ⟨reconstructedQuasiAntipode k F J hJ⟩

example [RigidCategory C] : (quasiBialgebra k F J hJ).IsQuasiHopf :=
  isQuasiHopf k F J hJ

#print axioms quasiEvaluation_coevaluation
#print axioms quasiCoevaluation_evaluation
#print axioms contractFirst
#print axioms contractSecond
#print axioms quasi_contract_first
#print axioms quasi_contract_second
#print axioms quasi_triangle
#print axioms quasi_triangle_inv
#print axioms quasiAntipodeOfIso
#print axioms reconstructedQuasiAntipode
#print axioms isQuasiHopf
