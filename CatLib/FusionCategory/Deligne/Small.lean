/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:44:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneProduct.Postcomposition
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion
public import CatLib.CategoryTheory.Linear.MonoidalTransport
public import CatLib.TensorCategory.Deligne.BraidedPairs
public import Mathlib.CategoryTheory.EssentiallySmall

/-! # A Deligne product in the common universe of its factors

Every object is a finite sum of pure pairs. Choosing a list of pairs
removes the universe of the indexing types used by the matrix model.
This works even when the ground field lives in another universe.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits TensorCategory
open scoped LinearTransport
set_option backward.isDefEq.respectTransparency false
universe v

/-- A Deligne product of two small categories is essentially small. -/
theorem TensorCategory.IsDeligneProduct.essentiallySmall
    {k : Type*} [Field k] {C D : Type v} {E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    [Preadditive E] [Linear k E] {J : C × D ⥤ E} (h : IsDeligneProduct k J) :
    EssentiallySmall.{v} E := by
  let := h.hasFiniteBiproducts
  let obj (l : Σ n, Fin n → C × D) : Skeleton E := toSkeleton (⨁ fun i => J.obj (l.2 i))
  refine (essentiallySmall_iff E).mpr ⟨small_of_surjective (f := obj) ?_, inferInstance⟩
  intro X
  obtain ⟨n, S, T, b, ⟨hb⟩, ⟨i⟩⟩ := h.exists_biproduct ((fromSkeleton E).obj X)
  refine ⟨⟨n, fun j => (S j, T j)⟩, toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (biproduct.uniqueUpToIso _ hb).symm ≪≫ i

/-- A small, monoidal Deligne product of multifusion categories. -/
theorem exists_multifusionDeligne (k : Type*) [Field k] [IsAlgClosed k]
    (C D : Type v) [Category.{v} C] [Category.{v} D]
    [MultifusionCategory k C] [MultifusionCategory k D] :
    ∃ (E : Type v) (_ : Category.{v} E) (_ : MultifusionCategory k E)
      (J : C × D ⥤ E) (_ : J.Monoidal), IsDeligneProduct k J := by
  let := AdmitsMultifusion.ofExisting k C
  let := AdmitsMultifusion.ofExisting k D
  have h := DeligneTensorProduct.isDeligneProduct_purePairs k C D
  let := h.essentiallySmall
  let e := Monoidal.equivalenceTransported (equivSmallModel.{v} (DeligneTensorProduct.FusionProduct k C D))
  have p := h.postcomp e.functor
  let m := p.isMultifusion
  let := m.rigid.some
  let := AdmitsMultifusion.withDuals k (Monoidal.Transported (equivSmallModel.{v} (DeligneTensorProduct.FusionProduct k C D)))
  exact ⟨_, inferInstance, inferInstance, DeligneTensorProduct.purePairs k C D ⋙ e.functor, inferInstance, p⟩

end CatLib
