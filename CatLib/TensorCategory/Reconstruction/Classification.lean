/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:32:22 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.FiberPair
public import CatLib.TensorCategory.Reconstruction.MonoidalComparison
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

/-! # Reconstruction of finite-dimensional bialgebras (EGNO 5.2.3) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe w

namespace FiberEnd
variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]
    {D : Type*} [Category* D] [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    [MonoidalCategory D] (G : D ⥤ ModuleCat.{w} k) [G.Monoidal]

/-- EGNO 5.2.3 for any two fiber functors, with independent source universes.
An isomorphism of bialgebras gives an equivalence by restriction of scalars. -/
theorem fiberEquivalent_iff (hF : IsFiberFunctor k F) (hG : IsFiberFunctor k G) :
    letI := ofFiberFunctor k F hF
    letI := ofFiberFunctor k G hG
    FiberEquivalent k F G ↔ Nonempty (End F ≃ₐc[k] End G) := by
  let := ofFiberFunctor k F hF
  let := ofFiberFunctor k G hG
  refine ⟨isomorphic_of_fiberEquivalent k F G hF hG, ?_⟩
  rintro ⟨e⟩
  exact ((reconstruction k F hF).trans
    (FiniteModuleRep.restrict_fiberEquivalent k e.symm)).trans (reconstruction k G hG).symm

end FiberEnd

namespace FiniteBialgebra
variable {k : Type w} [Field k]

theorem representations_congr {A B : FiniteBialgebra k} (h : A ≈ B) :
    A.representations ≈ B.representations := by
  obtain ⟨e⟩ := h
  exact FiniteModuleRep.restrict_fiberEquivalent k e.symm

end FiniteBialgebra

namespace FiberPair
variable {k : Type w} [Field k]
attribute [local instance] endStructure

/-- The comparison and the change of size are both equivalences over vector spaces. -/
theorem representations_endBialgebra (P : FiberPair k) :
    P.endBialgebra.representations ≈ P :=
  ((FiberEnd.reconstruction k P.F P.fiber).trans
    (FiniteModuleRep.restrict_fiberEquivalent k P.endEquiv)).symm

/-- EGNO Theorem 5.2.3. The two assignments are mutually inverse on classes. -/
def classification (k : Type w) [Field k] : Classes k ≃ FiniteBialgebra.Classes k where
  toFun := Quotient.map endBialgebra (fun _ _ => endBialgebra_congr)
  invFun := Quotient.map FiniteBialgebra.representations
    (fun _ _ => FiniteBialgebra.representations_congr)
  left_inv := Quotient.ind fun P => Quotient.sound P.representations_endBialgebra
  right_inv := Quotient.ind fun A => Quotient.sound A.endBialgebra_representations

@[simp] theorem classification_mk (P : FiberPair k) :
    classification k ⟦P⟧ = ⟦P.endBialgebra⟧ := rfl

@[simp] theorem classification_symm_mk (A : FiniteBialgebra k) :
    (classification k).symm ⟦A⟧ = ⟦A.representations⟧ := rfl

end FiberPair
end CatLib
