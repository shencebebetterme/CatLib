/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:43:42 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.Factorization
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Commutative

/-! # The ordinary dual factorization for a commutative induced Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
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
variable (k : Type u) [Field k] [IsAlgClosed k] {A B C : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)

open MonoidalOpposite MatrixCoefficient
attribute [local instance] FiniteTensorCategory.reverseTensor
local notation "H" => (s.induced k).val
local notation "P" => s.vectors k
local notation "U" => (P).F ⋙ (ModuleCat.isFG k).ι

/-- The convolution category of coherent sheaves on the finite scheme
of the kernel, in the coordinate algebra presentation. -/
abbrev sheaves : FiniteTensorCategory k (FiniteModuleRep k (H)) := by
  let := s.induced_finite k
  exact FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k (H))

def fiberDual [IsMulCommutative (s.induced k).val] :
    letI := s.sheaves k
    DualModel k A (P).Vec (FiniteModuleRep k (H)) := by
  let := s.sheaves k
  let : HasCoend (bifunctor (U)) := (s.kernelPair k).toRingFiberPair.coendExists
  let : FiniteDimensional k (Coend (U)) := s.induced_finite k
  let : IsMulCommutative (Coend (U)) := inferInstanceAs (IsMulCommutative (H))
  exact FiniteFiberFunctor.Dual.model (P)

/-- The dual of B acting on C via F factors as the tensor reverse of C
and modules over the commutative induced Hopf algebra. -/
theorem sheaf_factorization [IsMulCommutative (s.induced k).val] :
    letI := s.sheaves k
    letI := RestrictAction.action F C
    letI := RestrictAction.linearOfTensorFunctor F C k
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FiniteTensorCategory k D)
      (_ : DualModel k B C D)
      (j : Cᴹᵒᵖ ⥤ D) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (q : FiniteModuleRep k (H) ⥤ D) (_ : q.Monoidal) (_ : q.Additive)
      (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) j q := by
  let := s.sheaves k
  exact Ordinary.factorization k s (s.fiberDual k)

end CatLib.TensorExactSequence
