/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:39:36 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.DeligneSchur
public import CatLib.TensorCategory.Tannaka.SuperPullback
public import CatLib.RepresentationTheory.OrientedBrauer.PermutationObstruction
public import CatLib.CategoryTheory.Linear.Transfer
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Deligne's theorem on an essentially small symmetric tensor category

Transport the linear and tensor structures to a small model. A faithful
braided functor reflects permutation relations. This lets the small-model
theorem apply without comparing two separate choices of Schur objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open Tannaka TensorPermutation

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [EssentiallySmall.{u} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] [SymmetricCategory C]

/-- Passage from a small source to any essentially small one. -/
theorem isSuperTannakian_of_relations_of_essentiallySmall
    (h : ∀ X : C, ∃ n, HasRelation k X n) : IsSuperTannakian k C := by
  let E := equivSmallModel.{u} C
  let A := Monoidal.Transported E
  let e := Monoidal.equivalenceTransported E
  let := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  let := e.fullyFaithfulInverse.additive_ofFullyFaithful
  let := linearOfFullyFaithful k e.inverse e.fullyFaithfulInverse
  let := linearFunctor_ofFullyFaithful k e.inverse e.fullyFaithfulInverse
  let : e.symm.functor.Linear k := ‹e.inverse.Linear k›
  let : e.functor.Linear k := Equivalence.inverseLinear (R := k) e.symm
  let : HasFiniteProducts A := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let : Abelian A := abelianOfEquivalence e.inverse
  let : RigidCategory A := rigidCategoryOfEquivalence e.symm.toAdjunction
  let : MonoidalPreadditive A := monoidalPreadditive_of_faithful e.inverse
  let : MonoidalLinear k A := MonoidalLinear.ofFaithful k e.inverse
  let := LocallyFinite.of_faithful_exact k e.inverse
  let : IsMultitensorCategory k A := {}
  let : IsTensorCategory k A := {
    unit_scalars := (bijective_algebraMap_end_map_iff k e.inverse e.fullyFaithfulInverse _).mp
      (bijective_algebraMap_end_of_iso (Functor.Monoidal.εIso e.inverse)
        (IsTensorCategory.unit_scalars (k := k) (C := C))) }
  have ha : IsSuperTannakian k A := by
    apply isSuperTannakian_of_relations k
    intro X
    obtain ⟨n,hn⟩ := h (e.inverse.obj X)
    exact ⟨n,hn.reflect e.inverse⟩
  exact ha.pullback e.functor

/-- EGNO Theorem 9.11.5, existence over the original field. -/
theorem isSuperTannakian_of_schurFinite
    (h : ∀ X : C, ∃ (n : ℕ) (W : Type v) (_ : AddCommGroup W) (_ : Module k W)
      (_ : Nontrivial W) (π : Representation k (Equiv.Perm (Fin n)) W),
      ∀ Y : C, ∀ t : schurPoints k π X Y, t = 0) : IsSuperTannakian k C := by
  apply isSuperTannakian_of_relations_of_essentiallySmall k
  intro X
  obtain ⟨n,W,group,mod,nonzero,π,v⟩ := h X
  exact ⟨n,relation_of_zero_schurPoints k π X v⟩

/-- EGNO Theorem 9.11.4, existence over the original field. -/
theorem HasSubexponentialGrowth.isSuperTannakian_of_essentiallySmall
    (h : HasSubexponentialGrowth C) : IsSuperTannakian k C :=
  isSuperTannakian_of_relations_of_essentiallySmall k (h.exists_relation k)

end CatLib
