/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:58:19 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.CoherentSheaves
public import CatLib.TensorCategory.SchemeAction.Recognition.CoordinateCoalgebra
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

/-! # Dual factorization for an action of a specified finite group scheme -/

@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Recognition RelativeSequence FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k H : Type u} [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsMulCommutative H]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [MonoidalLeftAction (FiniteModuleRep k H) D] [LinearModuleCategory (FiniteModuleRep k H) D k]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [IsTensorFunctor k F]

/-- Basak–Gelaki, Corollary 5.2. For an equivariantization with coordinate
algebra H, the second factor is the category of H-modules with convolution
given by the original coproduct. -/
theorem factorization (d : Tests k H D) (r : Lift k H F) [r.comparison.IsEquivalence]
    (p : Preserves r d) (w : d.Coherent) :
    letI := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)
    letI := RestrictAction.action F D
    letI := RestrictAction.linearOfTensorFunctor F D k
    ∃ (E : Type (u+1)) (_ : Category.{u} E) (_ : FiniteTensorCategory k E)
      (_ : DualModel k C D E)
      (j : Dᴹᵒᵖ ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (q : FiniteModuleRep k H ⥤ E) (_ : q.Monoidal) (_ : q.Additive)
      (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) j q := by
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)
  let := TensorFunctor.limits k (F := F)
  let := FiniteLeftAdjoint.isRightAdjoint k F
  let a := Adjunction.ofIsRightAdjoint F
  let K := TensorFunctor.kernel k F
  let := K.isMonoidal
  let := K.finiteTensorCategory k
  let := K.isTensorFunctor_inclusion k
  let s := TensorExactSequence.of_kernel (r.normal a d) (r.dominant a)
  let e := d.coordinates r a s p w
  let : IsMulCommutative (s.induced k).val := by
    refine ⟨⟨fun x y => e.symm.injective ?_⟩⟩
    rw [map_mul,map_mul]
    exact IsMulCommutative.is_comm.comm _ _
  let := s.sheaves k
  let m := s.fiberDual k
  obtain ⟨t,lin,mon,_⟩ := FiniteModuleRep.restrict_fiberEquivalent k e.symm
  let := m.linear
  let := m.monoidal
  let := m.additive
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts t.functor
  let := t.functor.additive_of_preservesBinaryBiproducts
  exact TensorExactSequence.Ordinary.factorization k s (Q := FiniteModuleRep k H)
    ⟨t.trans m.equiv,inferInstanceAs (t.functor ⋙ m.equiv.functor).Monoidal,
      inferInstanceAs (t.functor ⋙ m.equiv.functor).Additive,
      inferInstanceAs ((t.functor ⋙ m.equiv.functor).Linear k)⟩

end CatLib.SchemeAction
