/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:32:56 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Classification

open CategoryTheory CatLib
universe w
variable (k : Type w) [Field k]

example (P Q : FiberPair k) :
    FiberPair.classification k ⟦P⟧ = FiberPair.classification k ⟦Q⟧ ↔
      FiberEquivalent k P.F Q.F :=
  (FiberPair.classification k).injective.eq_iff.trans Quotient.eq

example (A : FiniteBialgebra k) :
    (FiberPair.classification k).symm ⟦A⟧ = ⟦A.representations⟧ := rfl

example (A : Type*) [Ring A] [Bialgebra k A] [FiniteDimensional k A] :
    Nonempty ((FiniteBialgebra.ofLarge k A).A ≃ₐc[k] A) :=
  ⟨FiniteBialgebra.shrinkEquiv k A⟩

example {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear k C] [Linear k D] [FiniteAbelianCategory k C] [FiniteAbelianCategory k D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ ModuleCat.{w} k) (G : D ⥤ ModuleCat.{w} k) [F.Monoidal] [G.Monoidal]
    (hF : IsFiberFunctor k F) (hG : IsFiberFunctor k G) :
    letI := FiberEnd.ofFiberFunctor k F hF
    letI := FiberEnd.ofFiberFunctor k G hG
    FiberEquivalent k F G ↔ Nonempty (End F ≃ₐc[k] End G) :=
  FiberEnd.fiberEquivalent_iff k F G hF hG

#print axioms FiberEquivalent.refl
#print axioms FiberEquivalent.symm
#print axioms FiberEquivalent.trans
#print axioms FiberEnd.pullbackBialgEquiv
#print axioms FiberEnd.fiberEquivalent_iff
#print axioms FiniteBialgebra.shrinkEquiv
#print axioms FiberPair.endBialgebra_congr
#print axioms FiniteBialgebra.representations_congr
#print axioms FiberPair.representations_endBialgebra
#print axioms FiniteBialgebra.endBialgebra_representations
#print axioms FiberPair.classification
