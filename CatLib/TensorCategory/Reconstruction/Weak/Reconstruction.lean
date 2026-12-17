/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:18:20 +08:00
-/
module

public import CatLib.HopfAlgebra.Weak.FrobeniusSemisimple
public import CatLib.TensorCategory.Reconstruction.Weak.Antipode
public import CatLib.TensorCategory.Reconstruction.Weak.BalancedFrobenius
public import CatLib.TensorCategory.Reconstruction.Weak.Base
public import CatLib.TensorCategory.Reconstruction.Weak.Bialgebra
public import CatLib.TensorCategory.Reconstruction.Weak.TensorAction

/-! # Reconstruction from an R-bimodule tensor functor (EGNO 7.23.11)

The underlying vector-space functor F determines the algebra and the
comparison equivalence. A choice of separable Frobenius system on R
determines the weak Hopf structure. The target algebra recovers R and
the tensor product of representations splits the action of Δ(1).

The input `BimoduleTensor` expresses the relative tensor comparisons by
their universal property. It supplies no coproduct, counit, antipode,
Frobenius form or comparison equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k R : Type w} [Field k] [Ring R] [Algebra k R] {C : Type*} [Category* C]
    [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.LaxMonoidal]

open Limits FiberEnd FiberEnd.Weak

namespace BimoduleTensor
variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

variable [RightRigidCategory C]
    (B : BimoduleTensor R F)

attribute [local instance] monoidalCategory
local notation "Rep" => FiniteModuleRep k (End F)

/-- The weak Hopf structure associated to a specified system. In particular
the construction works over any field when the Frobenius system is given. -/
theorem weakHopf_of_system (s : FrobeniusSystem k R) :
    letI := B.oplax s
    letI := B.isSeparableFrobenius s
    letI := coalgebra k F
    IsWeakHopfAlgebra k (End F) (FiberEnd.antipode k F) := by
  let := B.oplax s
  have := B.isSeparableFrobenius s
  exact ⟨isWeakBialgebra k F, isWeakAntipode k F⟩

variable [PreservesFiniteColimits F] [F.Faithful]

/-- EGNO Proposition 7.23.11. For a faithful exact tensor functor to finite
R-bimodules the comparison is a tensor equivalence. The target subalgebra
is identified with R by `baseEquiv`, the unit action is εₜ(ab), and the
split inclusion identifies the tensor action with the coproduct. -/
theorem reconstruction [IsAlgClosed k] [FiniteDimensional k R] [IsSemisimpleRing R] :
    ∃ (_ : Coalgebra k (End F)) (S : End F →ₗ[k] End F),
      IsWeakHopfAlgebra k (End F) S ∧ FiniteDimensional k (End F) ∧
      LinearMap.range (WeakBialgebra.target k (End F)) = B.base.toSubmodule ∧
      (comparison k F).IsEquivalence ∧ Nonempty (comparison k F).Monoidal ∧
      (∀ (a : End F) (v : (𝟙_ Rep).V),
        (B.unitBaseEquiv ((𝟙_ Rep).ρ a v)).val =
          WeakBialgebra.target k (End F) (a * (B.unitBaseEquiv v).val)) ∧
      ∀ M N : Rep, ∃ (p : M.V ⊗ N.V ⟶ (M ⊗ N).V) (i : (M ⊗ N).V ⟶ M.V ⊗ N.V),
        i ≫ p = 𝟙 _ ∧ ∀ a : End F, p ≫ ModuleCat.ofHom ((M ⊗ N).ρ a) ≫ i =
          ModuleCat.ofHom (M.tensorAction N (Coalgebra.comul (R := k) a)) := by
  obtain ⟨s⟩ := FrobeniusSystem.exists_of_semisimple k R
  let := B.oplax s
  have := B.isSeparableFrobenius s
  exact ⟨coalgebra k F, FiberEnd.antipode k F, B.weakHopf_of_system s, FiberEnd.finiteDimensional k F,
    B.target_range, comparison_isEquivalence k F, ⟨comparisonMonoidal k F⟩, B.unit_action,
    fun M N => ⟨merge k F M N, Weak.split k F M N, split_merge k F M N,
      merge_action_split k F M N⟩⟩

end BimoduleTensor
end CatLib
