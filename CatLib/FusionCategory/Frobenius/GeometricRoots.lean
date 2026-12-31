/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:11:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConstantClosure
public import CatLib.FusionCategory.Frobenius.DiagonalActions

/-! # The ordered generic configuration over algebraically closed constants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension (Base w l)} {A : Constants P l}

local notation "𝕜" => AlgebraicClosure l

structure Frame (A : Constants P l) (K : Type) [Field K] [Algebra (AlgebraicClosure l) K]
    extends Realization A K where
  base : ∀ b : l, A.i (algebraMap l _ b) = algebraMap (Base w l) P.S (C b)

theorem frame (w : Fin n → ι) (l : Type) [Field l] [Finite l] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (AlgebraicClosure l) K) (_ : IsAlgClosed K),
      Nonempty (Frame (colorConstants w l) K) := by
  obtain ⟨K,f,u,h,⟨M⟩⟩ := realize (colorConstants w l)
  refine ⟨K,f,u,h,⟨M,fun b => ?_⟩⟩
  let R := Base w l
  let e := algebraMap l R
  let _ := ((algebraMap R (Sep R)).comp e).toAlgebra
  let j : AlgebraicClosure l →ₐ[l] Sep R := IsSepClosed.lift
  exact Subtype.ext (j.commutes b)

namespace Frame

variable (M : Frame A K) (Y : RootFrame P)

def x := M.j ∘ Y.root

theorem scalars (a : l) : M.j (Y.ordered (C a)) =
    algebraMap 𝕜 K (algebraMap l 𝕜 a) := by
  rw [Y.ordered_C,← M.base,M.constant]

theorem independent : AlgebraicIndependent 𝕜 (M.x Y) := by
  let _ := ((algebraMap 𝕜 K).comp (algebraMap l 𝕜)).toAlgebra
  have : IsScalarTower l 𝕜 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (Algebra.IsAlgebraic.algebraicIndependent_iff l 𝕜).mp
  have e : (aeval (M.x Y) (R := l)).toRingHom = M.j.comp Y.ordered := by
    apply ringHom_ext
    · intro a
      exact (aeval_C _ _).trans (M.scalars Y a).symm
    intro i
    rw [RingHom.comp_apply,Y.ordered_X]
    exact aeval_X _ _
  exact algebraicIndependent_iff_injective_aeval.mpr
    (show Injective (aeval (M.x Y) (R := l)).toRingHom from e.symm ▸ M.inj.comp Y.independent)

theorem base_subring {B : Subring K} (c : ∀ a, algebraMap 𝕜 K a ∈ B)
    (m : ∀ i, M.x Y i ∈ B) (r : Base w l) : M.j (algebraMap (Base w l) P.S r) ∈ B := by
  rw [← Y.over_base,RingHom.comp_apply]
  generalize coefficientMap w l r = q
  induction q using MvPolynomial.induction_on with
  | C a => rw [M.scalars]; exact c _
  | add p q hp hq => rw [map_add,map_add]; exact B.add_mem hp hq
  | mul_X p i hp => rw [map_mul,map_mul,Y.ordered_X]; exact B.mul_mem hp (m _)

variable (hn : (n:AlgebraicClosure l) ≠ 0)

abbrev field := fieldOf 𝕜 (units (M.independent Y) hn)

theorem x_mem (i) : M.x Y i ∈ M.field Y hn := by
  rw [field,field_eq]
  exact IntermediateField.subset_adjoin _ _ (mem_range_self i)

theorem contains (r : Base w l) : M.j (algebraMap _ P.S r) ∈ M.field Y hn :=
  M.base_subring Y (B := (M.field Y hn).toSubring) (M.field Y hn).algebraMap_mem (M.x_mem Y hn) r

theorem algebraic : Algebra.IsAlgebraic (M.field Y hn) K :=
  (M.above _ (M.contains Y hn)).1

theorem separable (s) : IsSeparable (M.field Y hn) (M.j s) :=
  (M.above _ (M.contains Y hn)).2 s

end Frame
end Detectors

end CatLib.Frobenius.External.Companion.Specialization
