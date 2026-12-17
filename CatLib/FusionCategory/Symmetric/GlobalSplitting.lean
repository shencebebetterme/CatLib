/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:44:28 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.IndTarget
public import CatLib.CategoryTheory.ReducedProduct.Frame
public import CatLib.TensorCategory.Tannaka.SuperResidue
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Deligne's existence theorem over a field extension

Finite-family splittings need not be compatible with each other.
Take a reduced product over an ultrafilter containing the tails of
the directed set of finite families. Each object then has a homogeneous
frame, because its rank was bounded independently of the family.
Every short exact sequence splits eventually. Reducing at a single
character of the unit endomorphism ring yields a super fiber functor
over a field extension.

This proves the field-extension step of EGNO 9.11.5 without a tensor
generator. Descent to the original field is a distinct question.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open TensorPermutation Filter Tannaka
attribute [local instance] Abelian.hasFiniteBiproducts

namespace SplittingTarget
variable (k : Type w) [Field k] {A : Type u} [SmallCategory A] [Abelian A]
    [Linear k A] [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A]
    [IsTensorCategory k A] [SymmetricCategory A]

/-- The inclusion order on finite collections of requested splittings. -/
abbrev Requests (A : Type u) [SmallCategory A] [Abelian A] :=
  Finset A × Finset {S : ShortComplex A // S.ShortExact}

/-- A solution for one finite collection, with a bound on the rank of
each object that does not depend on which other splittings were requested. -/
structure Stage (d : A → ℕ) (r : Requests A) where
  D : SplittingTarget.{u,u+1} k
  F : A ⥤ D.obj
  [braided : F.Braided]
  [additive : F.Additive]
  [linear : F.Linear k]
  L : D.obj
  odd : OddLine L
  seq : ∀ S ∈ r.2, Nonempty (S.val.map F).Splitting
  obj : ∀ X ∈ r.1, ∃ (m : ℕ) (p : Fin m → Bool), m < d X ∧
    Nonempty (F.obj X ≅ ⨁ fun j => OddLine.line L (p j))

attribute [instance] Stage.braided Stage.additive Stage.linear

variable [CharZero k]

/-- Apply the finite-family theorem to a single request. -/
theorem stage (d : A → ℕ) (h : ∀ X, HasRelation k X (d X)) (r : Requests A) :
    Nonempty (Stage k d r) := by
  obtain ⟨D,F,b,a,L,⟨odd⟩,t,seq,obj⟩ := finite_splitting k
    (fun S : r.2 => S.val.val) (fun S => S.val.property)
    (fun X : r.1 => X.val) (fun X => d X.val) (fun X => h X.val)
  have := t.toLinear
  exact ⟨⟨D,F,L,odd,fun S hs => seq ⟨S,hs⟩,fun X hx => obj ⟨X,hx⟩⟩⟩

/-- For any finite-family solutions, the reduced product simultaneously
splits the entire category and can be specialized at a residue field. -/
theorem specialize_closed (d : A → ℕ) (s : ∀ r : Requests A, Stage k d r) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (G : A ⥤ ModuleCat.{u} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z := by
  classical
  let V := Ultrafilter.of (atTop : Filter (Requests A))
  have tail (r : Requests A) : ∀ᶠ i in V, r ≤ i :=
    (eventually_ge_atTop r).filter_mono (Ultrafilter.of_le _)
  let C (i : Requests A) := (s i).D.obj
  let F (i : Requests A) : A ⥤ C i := (s i).F
  let L : ReducedProduct V.toFilter C := ⟨fun i => (s i).L⟩
  let J := ReducedProduct.functor V.toFilter F
  have : Simple (𝟙_ A) := RingCategory.simpleUnit k
  have nz : ¬ IsZero (𝟙_ (ReducedProduct V.toFilter C)) :=
    ReducedProduct.nonzero (fun i => (s i).D.nonzero)
  obtain ⟨K,field,alg,⟨t⟩⟩ := UnitCharacter.exists_field k nz
  let j := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  let u : UnitCharacter k (ReducedProduct V.toFilter C) (AlgebraicClosure K) :=
    ⟨j.toLinearMap.comp t.χ,(congrArg j t.id).trans (map_one j),
      fun f g => (congrArg j (t.comp f g)).trans (map_mul j _ _)⟩
  have frame (X : A) : Nonempty (SuperFrame L (J.obj X)) := by
    apply ReducedProduct.frame (d := d X)
    exact (tail ({X},∅)).mono fun i hi => (s i).obj X (hi.1 (Finset.mem_singleton_self _))
  let R : SuperFrame.Reduction k J (AlgebraicClosure K) :=
    ⟨L,ReducedProduct.oddLine L (fun i => (s i).odd),u,fun X => (frame X).some⟩
  refine ⟨_,inferInstance,inferInstance,inferInstance,R.functor,R.monoidal,R.involution,
    R.superFiberFunctorOver ?_⟩
  intro S hs
  apply ReducedProduct.splitting
  exact (tail (∅,{⟨S,hs⟩})).mono fun i hi =>
    (s i).seq ⟨S,hs⟩ (hi.2 (Finset.mem_singleton_self _))

/-- Forgetting algebraic closedness recovers specialization to an extension. -/
theorem specialize (d : A → ℕ) (s : ∀ r : Requests A, Stage k d r) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (G : A ⥤ ModuleCat.{u} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z := by
  obtain ⟨K,field,alg,_,G,m,z,h⟩ := specialize_closed k d s
  exact ⟨K,field,alg,G,m,z,h⟩

end SplittingTarget

variable (k : Type w) [Field k] [CharZero k] {A : Type u} [SmallCategory A] [Abelian A]
    [Linear k A] [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A]
    [IsTensorCategory k A] [SymmetricCategory A]

/-- The existence part of EGNO 9.11.5 over a field extension. Only a
nontrivial relation among permutation operators is needed for each object. -/
theorem exists_superFiberFunctorOver_of_relations (h : ∀ X : A, ∃ d, HasRelation k X d) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (G : A ⥤ ModuleCat.{u} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z := by
  choose d hd using h
  exact SplittingTarget.specialize k d fun r => (SplittingTarget.stage k d hd r).some

/-- Directly use the vanishing Schur functors in EGNO 9.11.5. The
representation may be any nonzero representation of the symmetric group. -/
theorem exists_superFiberFunctorOver_of_zero_schurPoints
    (h : ∀ X : A, ∃ (n : ℕ) (W : Type v) (_ : AddCommGroup W) (_ : Module k W)
      (_ : Nontrivial W) (π : Representation k (Equiv.Perm (Fin n)) W),
      ∀ Y : A, ∀ t : schurPoints k π X Y, t = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (G : A ⥤ ModuleCat.{u} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z := by
  apply exists_superFiberFunctorOver_of_relations
  intro X
  obtain ⟨n,W,group,mod,nonzero,π,v⟩ := h X
  exact ⟨n, relation_of_zero_schurPoints k π X v⟩

/-- The existence part of EGNO 9.11.4 over a field extension. -/
theorem HasSubexponentialGrowth.exists_superFiberFunctorOver [IsAlgClosed k]
    (h : HasSubexponentialGrowth A) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (G : A ⥤ ModuleCat.{u} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z :=
  exists_superFiberFunctorOver_of_relations k (h.exists_relation k)

end CatLib
