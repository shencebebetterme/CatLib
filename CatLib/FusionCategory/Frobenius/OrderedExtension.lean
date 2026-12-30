/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:24:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedCoordinates
public import CatLib.FusionCategory.Frobenius.SubgroupInvariants
public import CatLib.FusionCategory.Frobenius.AffineFrobenius

/-! # The same normalization for ordered and colored configurations

The kernel of the permutation action has the ordered polynomial ring
as its fixed ring. On the open, both presentations impose precisely
the same inertia relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {k L : Type} [Field k] [Field L]
namespace RootFrame

variable {P : NormalExtension (Base w k)} (Y : RootFrame P)

theorem invariant (s : P.S) (h : ∀ g : Y.perm.ker, g.val • s = s) :
    ∃ a, Y.ordered a = s := by
  let := (coefficientMap w k).toAlgebra
  let := Y.ordered.toAlgebra
  let : IsScalarTower (Base w k) (Ordered n k) P.S :=
    IsScalarTower.of_algebraMap_eq' Y.over_base.symm
  let : Algebra.IsIntegral (Ordered n k) P.S := Algebra.IsIntegral.tower_top (Base w k)
  refine kernel_invariants (R := Ordered n k) (π := Y.perm) Y.independent
    (fun g => Y.ker_iff g) (fun g a => ⟨_,(Y.ordered_equivariant g a).symm⟩) ?_ s h
  intro a ha
  obtain ⟨r,rfl⟩ := P.invariant a ha
  exact ⟨_,DFunLike.congr_fun Y.over_base r⟩

instance kernel_compact : CompactSpace Y.perm.ker :=
  isCompact_iff_compactSpace.mp (Y.perm.ker.isClosed_of_isOpen Y.open_kernel).isCompact

def extension : NormalExtension (Ordered n k) := by
  let := (coefficientMap w k).toAlgebra
  let := Y.ordered.toAlgebra
  let : IsScalarTower (Base w k) (Ordered n k) P.S :=
    IsScalarTower.of_algebraMap_eq' Y.over_base.symm
  let : Algebra.IsIntegral (Ordered n k) P.S := Algebra.IsIntegral.tower_top (Base w k)
  exact {
    S := P.S
    G := Y.perm.ker
    injective := Y.independent
    base := fun g => (Y.ker_iff g).mp g.property
    locally := fun s => (P.locally s).comp_continuous continuous_subtype_val
    invariant := Y.invariant }

def forget : Y.extension.G →* P.G := Y.perm.ker.subtype

theorem continuous_forget : Continuous Y.forget := continuous_subtype_val

theorem forget_injective : Function.Injective Y.forget := Subtype.val_injective

theorem forget_range : Y.forget.range = Y.perm.ker := Subgroup.range_subtype _

theorem forget_action (g : Y.extension.G) (a : P.S) :
    Y.forget g • a = g • (show Y.extension.S from a) := rfl

def orderedDivisor (w : Fin n → I) (k : Type) [Field k] : Ordered n k :=
  coefficientMap w k (divisor w k)

theorem ordered_inertia (g : Y.extension.G) :
    g ∈ Y.extension.inertia (orderedDivisor w k) ↔ Y.forget g ∈ P.inertia (divisor w k) := by
  have e : Y.ordered (orderedDivisor w k) = algebraMap (Base w k) P.S (divisor w k) :=
    DFunLike.congr_fun Y.over_base _
  constructor
  · rintro ⟨L,f,y,nz,a⟩
    exact ⟨L,f,y,fun h => nz ((congrArg y e).trans h),a⟩
  rintro ⟨L,f,y,nz,a⟩
  exact ⟨L,f,y,fun h => nz ((congrArg y e.symm).trans h),a⟩

end RootFrame
end CatLib.Frobenius.External.Companion.ColoredCoordinates
