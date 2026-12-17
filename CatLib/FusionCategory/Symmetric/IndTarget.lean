/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:16:19 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Linear
public import CatLib.FusionCategory.Symmetric.SuperTarget

/-! # Finite-family splitting from the original symmetric tensor category

The categorical enlargement for Deligne, *Catégories tensorielles*,
§§2.9–2.11 is the usual ind-completion followed by adjoining an odd line.
Thus every finite collection of objects and short exact sequences admits
one simultaneous scalar extension, starting from the tensor category alone.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SplittingTarget
open scoped IndTensor
open TensorPermutation
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type w) [Field k] (A : Type u) [SmallCategory A] [Abelian A]
    [Linear k A] [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A]
    [IsTensorCategory k A] [SymmetricCategory A]

/-- The ind-completion has a separator and compact unit. -/
abbrev ind : SplittingTarget.{u,u+1} k where
  obj := Ind A
  separates := ⟨_, Ind.isSeparator_range_yoneda⟩
  compact := IndTensor.compact (𝟙_ A)
  nonzero := by
    let : Simple (𝟙_ A) := RingCategory.simpleUnit k
    intro z
    apply Simple.not_isZero (𝟙_ A)
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Ind.yoneda.map_injective
    exact z.eq_of_src _ _

variable {A} [CharZero k] {ι τ : Type*} [Finite ι] [Finite τ]
    (S : ι → ShortComplex A) (hs : ∀ i, (S i).ShortExact) (X : τ → A)
include hs

/-- Finite-family splitting under the permutation identities provided by
vanishing of Schur functors. The same bounds work for every finite family. -/
theorem finite_splitting (d : τ → ℕ) (h : ∀ i, HasRelation k (X i) (d i)) :
    ∃ (D : SplittingTarget.{u,u+1} k) (F : A ⥤ D.obj) (_ : F.Braided) (_ : F.Additive)
      (L : D.obj), Nonempty (OddLine L) ∧ IsTensorFunctor k F ∧
      (∀ i, Nonempty ((S i).map F).Splitting) ∧
      ∀ i, ∃ (m : ℕ) (p : Fin m → Bool), m < d i ∧
        Nonempty (F.obj (X i) ≅ ⨁ fun j => if p j then L else 𝟙_ D.obj) := by
  let J : A ⥤ (ind k A).obj := Ind.yoneda
  let : J.Additive := IndTensor.additive
  let : J.Braided := IndTensor.yonedaBraided
  obtain ⟨D,e,L,b,t,r,q⟩ := split_families (C := ind k A) J S hs X d h
  let := e.braided
  let := e.additive
  let br : (J ⋙ e.F).Braided := inferInstance
  let ad : (J ⋙ e.F).Additive := inferInstance
  exact ⟨D,J ⋙ e.F,br,ad,L,b,t,r,q⟩

/-- The subexponential growth hypothesis implies the corresponding
finite-family splitting conclusion. -/
theorem finite_splitting_of_growth [IsAlgClosed k] (g : HasSubexponentialGrowth A) :
    ∃ (D : SplittingTarget.{u,u+1} k) (F : A ⥤ D.obj) (_ : F.Braided) (_ : F.Additive)
      (L : D.obj), Nonempty (OddLine L) ∧ IsTensorFunctor k F ∧
      (∀ i, Nonempty ((S i).map F).Splitting) ∧
      ∀ i, ∃ (m : ℕ) (p : Fin m → Bool),
        Nonempty (F.obj (X i) ≅ ⨁ fun j => if p j then L else 𝟙_ D.obj) := by
  choose d h using fun i => g.exists_relation k (X i)
  obtain ⟨D,F,b,a,L,l,t,r,q⟩ := finite_splitting k S hs X d h
  refine ⟨D,F,b,a,L,l,t,r,fun i => ?_⟩
  obtain ⟨m,p,_,iso⟩ := q i
  exact ⟨m,p,iso⟩

end SplittingTarget
end CatLib
