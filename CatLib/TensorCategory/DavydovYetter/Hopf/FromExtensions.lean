/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:08:51 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.GammaYoneda
public import CatLib.CategoryTheory.Homological.Relative.PathCycle
public import CatLib.CategoryTheory.Homological.Relative.NullPath

/-! # Cohomology classes of allowable strings (FGS §5.4)
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "a" => inductionAdjunction k H
local notation "D₀" => CategoryTheory.Functor.obj (F)
variable (X W : RelativeCenter (𝟭 (FiniteModuleRep k H)))
local notation "P₀" => fun A => doubleResolution k H (D₀ A)
local notation "CY" => fun A B n => Augmented.cocycles (P₀ A) k (D₀ B) n
variable (n : ℕ)
local notation "S₀" => ExtensionPath (V) (D₀ W) (D₀ X) n

/-- An actual natural-transformation cocycle as in (72). -/
def pathCycle (S : S₀) : Bar.cycles k (T) X W (n+1) :=
  (gammaCycle k H X W (n+1)).symm (S.factorCycle (a) k)

theorem classOf_pathCycle (S : S₀) :
    Bar.classOf k (T) X W (n+1) (pathCycle k H X W n S) =
      gammaClass k H X W (n+1) (S.eta (a) k) := by
  exact (gammaClass_classOf k H X W (n+1) (S.factorCycle (a) k)).symm.trans
    (congrArg (gammaClass k H X W (n+1)) (S.classOf_factorCycle (a) k))

/-- Changing the filling of (15) changes the result by a coboundary. -/
theorem pathCycle_comparison (S : S₀) (g : CY X W (n+1))
    (h : S.Comparison k (P := P₀ X) g) :
    Bar.classOf k (T) X W (n+1) (pathCycle k H X W n S) =
      Bar.classOf k (T) X W (n+1) ((gammaCycle k H X W (n+1)).symm g) := by
  rw [classOf_pathCycle, ← gammaClass_classOf]
  exact congrArg (gammaClass k H X W (n+1)) ((S.bar_comparison_iff (a) k g).mp h)

theorem pathCycle_eq_iff (S S' : S₀) :
    Bar.classOf k (T) X W (n+1) (pathCycle k H X W n S) =
      Bar.classOf k (T) X W (n+1) (pathCycle k H X W n S') ↔
        Relation.EqvGen ExtensionPath.Step S S' := by
  rw [classOf_pathCycle, classOf_pathCycle, (gammaClass k H X W (n+1)).injective.eq_iff,
    ExtensionPath.eta_eq_iff]

/-- The zero test expressed entirely in terms of the extension. -/
theorem pathCycle_zero_iff (S : S₀) :
    Bar.classOf k (T) X W (n+1) (pathCycle k H X W n S) = 0 ↔
      Relation.EqvGen ExtensionPath.Step S
        (ExtensionPath.nullPath (V) (D₀ W) (D₀ X) n) := by
  rw [classOf_pathCycle, EmbeddingLike.map_eq_zero_iff, ExtensionPath.eta_zero_iff]

variable (Y : FiniteModuleRep k (reconstructed k H))

/-- Degree two reduces to the pullback test in FGS Lemma 2.7.
There is no test for paths of resolutions on the right-hand side. -/
theorem pathCycle_two_zero_iff (S : RelativeExtension (V) (D₀ W) Y)
    (Q : RelativeExtension (V) Y (D₀ X)) :
    Bar.classOf k (T) X W (1+1) (pathCycle k H X W 1 ((ExtensionPath.one S).snoc Q)) = 0 ↔
      ∃ E : RelativeExtension (V) (D₀ W) Q.middle, S.Maps E (𝟙 _) Q.i := by
  rw [classOf_pathCycle k H X W 1, EmbeddingLike.map_eq_zero_iff, ExtensionPath.eta,
    EmbeddingLike.map_eq_zero_iff]
  refine (S.seq.splice_zero_iff_pullback (a) k Q.seq).trans ?_
  constructor
  · rintro ⟨M, i, q, h, d⟩
    exact ⟨⟨M, i, q, h⟩, d⟩
  · rintro ⟨E, d⟩
    exact ⟨_, _, _, E.seq, d⟩

end CatLib.DavydovYetter.Hopf
