/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:37:32 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.ReductionExact
public import CatLib.TensorCategory.Tannaka.ReductionParity

/-! # Super fiber functors over a residue field

A simultaneous splitting of objects and short exact sequences gives
a super fiber functor after a field extension. The source remains
linear over the original field throughout. Specializing to the trivial
extension recovers the usual super fiber functor predicate.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open Tannaka Functor.LaxMonoidal

variable {A : Type*} [Category* A] [Abelian A] [MonoidalCategory A] [BraidedCategory A]

/-- A super fiber functor over an extension of the field of definition. -/
structure Tannaka.IsSuperFiberFunctorOver (k : Type*) [Field k] [Linear k A]
    {K : Type w} [Field K] [Algebra k K] (G : A ⥤ ModuleCat.{w} K)
    [G.Monoidal] (z : TensorAut G) : Prop where
  faithful : G.Faithful
  linear : G.Linear k
  preservesFiniteLimits : PreservesFiniteLimits G
  preservesFiniteColimits : PreservesFiniteColimits G
  finite : ∀ X, FiniteDimensional K (G.obj X)
  square : z * z = 1
  braided : ∀ X Y, μ G X Y ≫ G.map (β_ X Y).hom =
    (Parity.sign K (z.asIso.hom.hom.app X) (z.asIso.hom.hom.app Y) ≫
      (β_ (G.obj X) (G.obj Y)).hom) ≫ μ G Y X

variable {k : Type w} [Field k] [Linear k A]

theorem Tannaka.isSuperFiberFunctorOver_self_iff (G : A ⥤ ModuleCat.{w} k)
    [G.Monoidal] (z : TensorAut G) :
    IsSuperFiberFunctorOver k G z ↔ IsSuperFiberFunctor G z :=
  ⟨fun h => ⟨⟨h.faithful,h.linear,h.preservesFiniteLimits,h.preservesFiniteColimits,h.finite⟩,
    h.square,h.braided⟩, fun h =>
    ⟨h.faithful,h.linear,h.preservesFiniteLimits,h.preservesFiniteColimits,h.finite,
      h.square,h.braided⟩⟩

namespace SuperFrame.Reduction

variable [CharZero k] [RightRigidCategory A] [MonoidalPreadditive A]
    [MultiringCategory k A] [Simple (𝟙_ A)] {C : Type*} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {F : A ⥤ C} [F.Braided] [F.Additive] [F.Linear k]

/-- The reduced coordinates are a super fiber functor over the chosen field. -/
theorem superFiberFunctorOver {K : Type*} [Field K] [Algebra k K] (D : Reduction k F K)
    (h : ∀ S : ShortComplex A, S.ShortExact → Nonempty (S.map F).Splitting) :
    IsSuperFiberFunctorOver k D.functor D.involution := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hf := D.tensorFunctor h
  exact ⟨hf.toFaithful, hf.toLinear, (D.exact h).1, (D.exact h).2, D.finite,
    D.involution_square, D.braided⟩

/-- Reduction at a maximal ideal of the unit endomorphism ring. -/
theorem exists_superFiberFunctorOver (k : Type w) [Field k] [CharZero k] [Linear k A]
    [MultiringCategory k A] [Linear k C] [MonoidalLinear k C]
    (F : A ⥤ C) [F.Braided] [F.Additive] [F.Linear k]
    (nz : ¬ IsZero (𝟙_ C)) {L : C} (u : OddLine L)
    (seq : ∀ S : ShortComplex A, S.ShortExact → Nonempty (S.map F).Splitting)
    (obj : ∀ X, Nonempty (SuperFrame L (F.obj X))) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra k K) (G : A ⥤ ModuleCat.{v} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z := by
  obtain ⟨K, field, alg, ⟨t⟩⟩ := UnitCharacter.exists_field k nz
  let D : Reduction k F K := ⟨L,u,t,fun X => (obj X).some⟩
  exact ⟨K,field,alg,D.functor,D.monoidal,D.involution,D.superFiberFunctorOver seq⟩

end SuperFrame.Reduction
end CatLib
