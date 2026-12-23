/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:28:40 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.HopfEndpoints
public import CatLib.TensorCategory.Reconstruction.FiniteFiberFunctor

/-! # The ordinary dual factorization for a prescribed Hopf fiber functor -/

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
  finDual dualCop tensor dualTensor small existsU fin
variable {i : FiniteModuleRep k H ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)
local notation "U" => forget k H
local notation "W" => TensorExactSequence.fiber k (i:=i) (F:=F)
local notation "V" => (s.vectors k).F ⋙ (ModuleCat.isFG k).ι
local notation "D" => WithConv (Module.Dual k H)
local notation "Q" => FiniteModuleRep k (Coopposite (D))

variable (e : letI := s.fiberMonoidal k
              MonoidallyIsomorphic (forget k H) (TensorExactSequence.fiber k (i:=i) (F:=F)))

include e in
/-- The standard fiber identifies the second factor with representations
of the coopposite convolution dual. -/
theorem ordinary_model : Nonempty (DualModel k (FiniteModuleRep k H) (s.vectors k).Vec (Q)) := by
  let := s.fiberMonoidal k
  let (X : FiniteModuleRep k H) : FiniteDimensional k ((V).obj X) := (s.vectors k).fiber.finite X
  let : HasCoend (bifunctor (V)) := (s.kernelPair k).toRingFiberPair.coendExists
  let : FiniteDimensional k (Coend (V)) := s.induced_finite k
  let P : FiberFunctor k (FiniteModuleRep k H) := ⟨W,s.isFiber k⟩
  have t : MonoidallyIsomorphic (V) (W) := P.toFinite_toFiber
  let E : FiniteModuleRep k H ≌ FiniteModuleRep k H := CategoryTheory.Equivalence.refl
  let : E.functor.Monoidal := inferInstanceAs (𝟭 (FiniteModuleRep k H)).Monoidal
  have u : MonoidallyIsomorphic (E.functor ⋙ (U)) (U) :=
    ⟨Functor.leftUnitor (U), inferInstanceAs (Functor.leftUnitor (U)).hom.IsMonoidal⟩
  obtain ⟨j,hj⟩ := (t.trans e.symm).trans u.symm
  let b : Coend (V) ≃ₐc[k] D := (pushBialgEquiv (V) (U) E j).trans (DualCoend.equivalence k H)
  let r := (MulOpposite.cooppositeEquivOp (finite_antipode_bijective k (Coend (V)))).symm.trans
    (DualCoend.coopposite k b)
  exact ⟨FiniteFiberFunctor.Dual.modelAlong (s.vectors k) r⟩

include e in
theorem ordinary_factorization :
    letI := RestrictAction.action F C
    letI := RestrictAction.linearOfTensorFunctor F C k
    ∃ (L : Type (u+1)) (_ : Category.{u} L) (_ : FiniteTensorCategory k L)
      (_ : DualModel k B C L)
      (j : Cᴹᵒᵖ ⥤ L) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (q : (Q) ⥤ L) (_ : q.Monoidal) (_ : q.Additive)
      (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) j q :=
  Ordinary.factorization k s (ordinary_model k H s e).some

end CatLib.FiniteModuleRep.Standard
