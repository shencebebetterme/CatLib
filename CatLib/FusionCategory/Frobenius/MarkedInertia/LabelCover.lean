/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:14:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.TameDeck
public import CatLib.FusionCategory.Frobenius.OrderedQuotient

/-! # Using the same normalization for the cover with ordered roots
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open ColoredBraid Sphere ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] (M : Detectors.Frame (colorConstants w l) K)
    (Y : RootFrame (colorExtension w l))

local notation "𝕜" => AlgebraicClosure l

open RootFrame

def labelConstants : Constants Y.extension l where
  i := (colorConstants w l).i
  base g := (colorConstants w l).base (Y.forget g)

theorem label_degree (g : Y.extension.G) :
    (labelConstants Y).degree g = (colorConstants w l).degree (Y.forget g) := by
  apply (labelConstants Y).unique
  intro x
  rw [(labelConstants Y).acts]
  exact ((colorConstants w l).acts _ _).symm

def labelChart : OpenChart (labelConstants Y) (orderedDivisor w l) where
  A := by
    have := Y.compact_subgroup (colorChart w l).cont
    exact ProfiniteGrp.of (Y.subgroup (colorChart w l).π)
  π := Y.restricted (colorChart w l).π
  cont := Y.continuous_restricted (colorChart w l).cont
  onto := Y.surjective_restricted
  unramified := Y.restricted_unramified (colorChart w l).unramified
  d := (colorChart w l).d.comp (Y.subgroup (colorChart w l).π).subtype
  continuous_degree := (colorChart w l).continuous_degree.comp continuous_subtype_val
  degree g := ((colorChart w l).degree (Y.forget g)).trans (label_degree Y g).symm

def forgetLabels : (labelChart Y).A →* (colorChart w l).A :=
  (Y.subgroup (colorChart w l).π).subtype

def forgetGeometric : (labelChart Y).B →* (colorChart w l).B :=
  ((forgetLabels Y).comp (labelChart Y).i).codRestrict (colorChart w l).d.ker
    (fun x => (show (labelChart Y).d.ker from x).2)

theorem forget_continuous : Continuous (forgetGeometric Y) :=
  ((colorChart w l).inclusion.continuous.isClosedEmbedding
    (colorChart w l).inclusion.injective).isInducing.continuous_iff.mpr
    ((show Continuous (forgetLabels Y) from continuous_subtype_val).comp
      (labelChart Y).inclusion.continuous)

theorem forget_kernel : (colorChart w l).π.ker ≤ Y.perm.ker := by
  intro g m
  have u : g ∈ (colorExtension w l).relations (divisor w l) :=
    (QuotientGroup.eq_one_iff _).mp m
  exact relations_le (Y.perm.ker.isClosed_of_isOpen Y.open_kernel) (fun _ => Y.unramified _) u

theorem forget_open : IsOpen ((forgetGeometric Y).range : Set (colorChart w l).B) := by
  let X := colorChart w l
  have e : ((forgetGeometric Y).range : Set X.B) = X.i ⁻¹' (Y.subgroup X.π : Set X.A) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (show Y.subgroup X.π from (labelChart Y).i x).2
    intro h
    let a : Y.subgroup X.π := ⟨X.i y,h⟩
    exact ⟨(⟨a,(show X.d.ker from y).2⟩ : (labelChart Y).d.ker),rfl⟩
  rw [e]
  exact (Y.isOpen_subgroup X.cont X.onto (forget_kernel Y)).preimage X.inclusion.continuous

def labelTame (p : ℕ) : (labelChart Y).B →* (colorChart w l).tameGroup p :=
  ((colorChart w l).tameMap p).comp (forgetGeometric Y)

theorem label_continuous (p : ℕ) : Continuous (labelTame Y p) :=
  ((colorChart w l).tame_continuous p).comp (forget_continuous Y)

theorem label_index (p : ℕ) : (labelTame Y p).range.FiniteIndex := by
  have : Finite ((colorChart w l).B ⧸ (forgetGeometric Y).range) :=
    Subgroup.quotient_finite_of_isOpen _ (forget_open Y)
  have : (forgetGeometric Y).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [labelTame,MonoidHom.range_comp]
  exact Subgroup.FiniteIndex.map_of_surjective (forgetGeometric Y).range ((colorChart w l).tame_onto p)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
