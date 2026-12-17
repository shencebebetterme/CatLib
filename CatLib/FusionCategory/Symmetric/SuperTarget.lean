/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:59:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SignedInvolution
public import CatLib.FusionCategory.Symmetric.FiniteSplitting

/-! # Super splitting without a pre-existing odd line

Adjoin the sign representation to an arbitrary splitting target. The
trivial-involution inclusion is a braided tensor functor, so the original
source, its permutation identities and its short exact sequences may
all be used unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SplittingTarget
open Involutions TensorPermutation
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type w} [Field k] [CharZero k] (C : SplittingTarget.{v,u} k)

/-- Objects with involution, with the sign rule for the interchange. -/
def withParity : SplittingTarget.{v,u} k := by
  have := hasColimitsOfSizeShrink.{0,0} C.obj
  exact {
    obj := B ⥤ C.obj
    symm := (Involutions.parity C.obj).koszul k
    separates := Involutions.hasSeparator
    compact := Involutions.compact_const k (𝟙_ C.obj)
    nonzero := fun h => C.nonzero (((evaluation B C.obj).obj star).map_isZero h)
  }

/-- Extension by the trivial involution. -/
def trivialInvolution : Extension C C.withParity where
  F := Functor.const B
  braided := Involutions.braided_const C.obj k
  additive := ⟨by intros; rfl⟩
  linear := ⟨by intros; rfl⟩
  left := by
    have : HasLimits C.obj := hasLimits_of_hasColimits_of_hasSeparator
    have := hasLimitsOfSizeShrink.{0,0} C.obj
    exact (constLimAdj (C := C.obj) (J := B)).isLeftAdjoint

variable {C} {A : Type*} [Category* A] [Abelian A] [Linear k A] [MonoidalCategory A]
    [RigidCategory A] [MonoidalPreadditive A] [IsTensorCategory k A] [SymmetricCategory A]
    (J : A ⥤ C.obj) [J.Additive] [J.Braided] [J.Linear k] [PreservesFiniteColimits J]
    {ι τ : Type*} [Finite ι] [Finite τ] (S : ι → ShortComplex A)
    (hs : ∀ i, (S i).ShortExact) (X : τ → A)
include hs

/-- Simultaneous finite-family splitting starting with a symmetric
enlargement, without an odd line assumption. -/
theorem split_families (d : τ → ℕ) (h : ∀ i, HasRelation k (X i) (d i)) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D) (L : D.obj),
      Nonempty (OddLine L) ∧ IsTensorFunctor k (J ⋙ e.F) ∧
      (∀ i, Nonempty ((S i).map (J ⋙ e.F)).Splitting) ∧
      ∀ i, ∃ (m : ℕ) (p : Fin m → Bool), m < d i ∧
        Nonempty (e.F.obj (J.obj (X i)) ≅ ⨁ fun j => if p j then L else 𝟙_ D.obj) := by
  let L : C.withParity.obj := Involutions.odd C.obj
  let u : OddLine L := Involutions.oddLine C.obj k
  let : HasRightDual L := Involutions.dual C.obj
  obtain ⟨D,e,_,r,b⟩ := split_objects_and_sequences (C := C.withParity) S hs u X d
    (J ⋙ C.trivialInvolution.F) h
  exact ⟨D,C.trivialInvolution.comp e,e.F.obj L,⟨u.map e.F⟩,
    tensorFunctor (C := D) _,r,b⟩

/-- In the subexponential case the ranks are uniformly bounded object by
object, independently of the exact sequences which need splitting. -/
theorem split_families_of_growth [IsAlgClosed k] (h : HasSubexponentialGrowth A) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D) (L : D.obj),
      Nonempty (OddLine L) ∧ IsTensorFunctor k (J ⋙ e.F) ∧
      (∀ i, Nonempty ((S i).map (J ⋙ e.F)).Splitting) ∧
      ∀ i, ∃ (m : ℕ) (p : Fin m → Bool),
        Nonempty (e.F.obj (J.obj (X i)) ≅ ⨁ fun j => if p j then L else 𝟙_ D.obj) := by
  choose d r using fun i => h.exists_relation k (X i)
  obtain ⟨D,e,L,u,t,b,q⟩ := split_families (C := C) J S hs X d r
  refine ⟨D,e,L,u,t,b,fun i => ?_⟩
  obtain ⟨m,p,_,iso⟩ := q i
  exact ⟨m,p,iso⟩

end SplittingTarget
end CatLib
