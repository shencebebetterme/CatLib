/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:06:12 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.FiberRestriction

/-! # Fiber functors and exact factorizations -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory FiniteTensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A B C W : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Monoidal] [j.Additive] [IsTensorFunctor k j]

open FiniteFiberFunctor

/-- A fiber functor on each factor suffices. The partner is the tensor
reverse of the dual at the module induced from the second fiber functor. -/
theorem Exact.fiber_partner [i.Full] [j.Full] (h : Exact (k := k) i j)
    (P : FiniteFiberFunctor k A) (R : FiniteFiberFunctor k C) :
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FiniteTensorCategory k D),
      AreCategoricallyMoritaEquivalent.{u+1,u} k B D ∧ Nonempty (FiniteFiberFunctor k D) := by
  obtain ⟨W,_,_,_,_,_,_,T,Q,_,_,U,_,_,E,_,_,q,d,b,V,t,mon,add,tens,ff,
      ld,le,tb,td,te,_,reg,_⟩ := h.exists_dual_extension (Vec.exact R)
        (Vec.indecomposable R) ⟨_,Vec.nonzero R⟩
  have ex := ModuleWeight.exact k tb
  obtain ⟨F,_,_,_⟩ := regular_restriction b ex i (line_orbit R i T reg)
  exact ⟨Eᴹᵒᵖ,inferInstance,inferInstance,
    ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ex,⟨b.witness⟩⟩,
    ⟨pullFiber F P⟩⟩

/-- Basak–Gelaki, Corollary 5.10 for arbitrary finite-dimensional Hopf algebras. -/
theorem hopf_partner (k : Type u) [Field k] [IsAlgClosed k]
    {H K : Type u} [Ring H] [Ring K] [HopfAlgebra k H] [HopfAlgebra k K]
    [FiniteDimensional k H] [FiniteDimensional k K]
    {B : Type (u+1)} [Category.{u} B] [FiniteTensorCategory k B] :
    letI := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)
    letI := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k K)
    ∀ (i : FiniteModuleRep k H ⥤ B) [i.Monoidal] [i.Additive] [IsTensorFunctor k i] [i.Full]
      (j : FiniteModuleRep k K ⥤ B) [j.Monoidal] [j.Additive] [IsTensorFunctor k j] [j.Full],
      Exact (k := k) i j →
      ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FiniteTensorCategory k D),
        AreCategoricallyMoritaEquivalent.{u+1,u} k B D ∧ Nonempty (FiniteFiberFunctor k D) := by
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k K)
  intro i _ _ _ _ j _ _ _ _ h
  exact h.fiber_partner
    (show FiberFunctor k (FiniteModuleRep k H) from
      ⟨FiniteModuleRep.forget k H,FiniteModuleRep.isFiberFunctor k H⟩).toFinite
    (show FiberFunctor k (FiniteModuleRep k K) from
      ⟨FiniteModuleRep.forget k K,FiniteModuleRep.isFiberFunctor k K⟩).toFinite

end CatLib.FiniteFactorization
