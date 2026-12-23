/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:38:35 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.HopfSequence
public import CatLib.TensorCategory.Factorization.Relabel

/-! # Identifying both endpoints of the dual with the same Hopf category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.Standard
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u

open MonoidalOpposite MatrixCoefficient TensorExactSequence
variable (k H : Type u) [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {B C : Type (u+1)} [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C]
attribute [local instance] FiniteTensorCategory.reverseTensor QuantumDouble.dualHopfAlgebra
  finDual dualCop tensor dualTensor repTensor
variable {i : FiniteModuleRep k H ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)
local notation "D" => WithConv (Module.Dual k H)
local notation "Q" => FiniteModuleRep k (Coopposite (D))

variable (e : letI := s.fiberMonoidal k
              MonoidallyIsomorphic (forget k H) (TensorExactSequence.fiber k (i:=i) (F:=F)))

open FiniteFactorization
local notation "X" => FiniteModuleRep k (D)

/-- The dual at the regular quotient module is an exact product of
two copies of the ordinary convolution dual representation category. -/
def DualSquare (F : B ⥤ C) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] : Prop :=
    letI := RestrictAction.action F C
    letI := RestrictAction.linearOfTensorFunctor F C k
    ∃ (L : Type (u+1)) (_ : Category.{u} L) (_ : FiniteTensorCategory k L)
      (_ : DualModel k B C L)
      (r : (X) ⥤ L) (_ : r.Monoidal) (_ : r.Additive) (_ : IsTensorFunctor k r) (_ : r.Full)
      (p : (X) ⥤ L) (_ : p.Monoidal) (_ : p.Additive)
      (_ : IsTensorFunctor k p) (_ : p.Full),
      Exact (k := k) r p

include e in
theorem ordinary_square [Coalgebra.IsCocomm k H] (E : (X) ≌ Cᴹᵒᵖ)
    [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear k] :
    DualSquare k H F := by
  let := RestrictAction.action F C
  let := RestrictAction.linearOfTensorFunctor F C k
  obtain ⟨L,_,_,d,j,_,_,_,_,q,_,_,_,_,x⟩ := ordinary_factorization k H s e
  let b : Coopposite (D) ≃ₐc[k] D :=
    (MulOpposite.cooppositeEquivOp (finite_antipode_bijective k (D))).trans
      (FiniteFiberFunctor.Dual.commOp (k:=k) (A:=D)).symm
  let G : (X) ≌ (Q) := restrictEquivalence k b.toAlgEquiv
  let : G.functor.Monoidal := restrictMonoidal k b.toBialgHom
  let : G.functor.Additive := inferInstanceAs (restrict k b.toBialgHom.toAlgHom).Additive
  let : G.functor.Linear k := inferInstanceAs ((restrict k b.toBialgHom.toAlgHom).Linear k)
  exact ⟨L,inferInstance,inferInstance,d,E.functor ⋙ j,inferInstance,inferInstance,
    relabel_tensor (k:=k) (i:=j) E,inferInstance,G.functor ⋙ q,inferInstance,inferInstance,
    relabel_tensor (k:=k) (i:=q) G,inferInstance,x.relabel E G⟩

end CatLib.FiniteModuleRep.Standard
