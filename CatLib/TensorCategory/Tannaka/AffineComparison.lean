/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:24:14 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Supercommutative
public import CatLib.TensorCategory.CoendReconstruction.MonoidalComparison

/-! # Reconstruction with prescribed parity (EGNO 9.11.9)

The coordinate version of the change of Hopf structure keeps the
coalgebra fixed. Consequently the comparison of 1.10.1 already has
the correct underlying comodules. Their canonical parity is exactly
the operator on the given super fiber functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Tannaka
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k : Type u} [Field k] [NeZero (2 : k)]
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [Linear k C] [BraidedCategory C]
    [RightRigidCategory C] {F : C ⥤ ModuleCat.{u} k} [F.Monoidal]
    {z : TensorAut F} (h : IsSuperFiberFunctor F z)

namespace MatrixCoefficient
variable [F.Additive] [∀ X, FiniteDimensional k (F.obj X)] [HasCoend (bifunctor F)]

/-- The affine supergroup of tensor automorphisms in coordinate form. -/
def supergroup : AffineSupergroup k (Coend F) :=
  (parityCharacter h.square).group (parityCharacter_supercommutative h)

/-- The distinguished point acting by parity on the coordinates by conjugation. -/
def parityPoint : AffineSupergroup.ParityPoint k (Coend F) (supergroup h) :=
  (parityCharacter h.square).parityPoint (parityCharacter_supercommutative h)

/-- Lift the canonical comparison with comodules to Rep(G,z). -/
def superComparison : C ⥤ (parityPoint h).Rep :=
  comparison F ⋙ (parityPoint h).withParity

theorem comparison_parity (X : C) (x : F.obj X) :
    (parityPoint h).action ((comparison F).obj X) (show ((comparison F).obj X).obj from x) =
      (show F.obj X from (z.asIso.hom.hom.app X).hom x) := by
  rw [AffineSupergroup.ParityPoint.action_apply]
  exact contract_evaluate F (CategoryTheory.End.of z.asIso.hom.hom) X x

theorem superComparison_isEquivalence [EssentiallySmall.{u} C] :
    (superComparison h).IsEquivalence := by
  let := h.linear
  let := h.faithful
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  let := comparison_isEquivalence F
  unfold superComparison
  infer_instance

end MatrixCoefficient

open MatrixCoefficient

/-- EGNO 9.11.9 for an arbitrary super fiber functor. The size bound
allows formation of the coend in the universe of the ground field. -/
theorem Tannaka.IsSuperFiberFunctor.reconstruct_affine [EssentiallySmall.{u} C] :
    letI := h.finite
    letI := h.linear
    letI := h.preservesFiniteLimits
    letI := F.additive_of_preserves_binary_products
    letI := MatrixCoefficient.hasCoend F
    (superComparison h).IsEquivalence := by
  let := h.finite
  let := h.linear
  let := h.preservesFiniteLimits
  let := F.additive_of_preserves_binary_products
  let := MatrixCoefficient.hasCoend F
  exact superComparison_isEquivalence h

end CatLib
