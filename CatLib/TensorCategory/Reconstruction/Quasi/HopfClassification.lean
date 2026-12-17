/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:53:32 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.HopfPairs
public import CatLib.TensorCategory.Reconstruction.Quasi.Antipode

/-! # Reconstruction of finite-dimensional quasi-Hopf algebras (EGNO Theorem 5.13.7)

The two assignments of §5.12 restrict to the rigid case. A linear monoidal
equivalence already identifies the quasi-fiber functors up to twist by 5.12.8.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiFiberTensorCategory

universe w
variable {k : Type w} [Field k]

/-- Rigidity equips the reconstructed quasi-bialgebra with a bijective quasi-antipode. -/
theorem end_isQuasiHopf (P : QuasiFiberTensorCategory k) :
    P.endQuasiBialgebra.Q.IsQuasiHopf :=
  FiberEnd.isQuasiHopf k P.F P.J P.normalized

/-- The quasi-Hopf algebra of endomorphisms of a chosen quasi-fiber functor. -/
def endQuasiHopfAlgebra (P : QuasiFiberTensorCategory k) : FiniteQuasiHopfAlgebra k :=
  ⟨P.endQuasiBialgebra, P.end_isQuasiHopf⟩

/-- A linear monoidal equivalence suffices, independently of the choices of functors. -/
theorem endQuasiHopfAlgebra_congr {P R : QuasiFiberTensorCategory k} (h : P ≈ R) :
    P.endQuasiHopfAlgebra ≈ R.endQuasiHopfAlgebra :=
  QuasiFiberPair.endQuasiBialgebra_congr ((equivalent_iff P R).mp h)

/-- EGNO Theorem 5.13.7. Tensor equivalence classes of finite tensor categories
admitting a quasi-fiber functor correspond to finite-dimensional quasi-Hopf
algebras modulo twists and isomorphisms. -/
def classification (k : Type w) [Field k] : Classes k ≃ FiniteQuasiHopfAlgebra.Classes k :=
  classificationOfAntipode end_isQuasiHopf

@[simp] theorem classification_mk (P : QuasiFiberTensorCategory k) :
    classification k ⟦P⟧ = ⟦P.endQuasiHopfAlgebra⟧ := rfl

@[simp] theorem classification_symm_mk (A : FiniteQuasiHopfAlgebra k) :
    (classification k).symm ⟦A⟧ = ⟦A.representations⟧ := rfl

end CatLib.QuasiFiberTensorCategory
