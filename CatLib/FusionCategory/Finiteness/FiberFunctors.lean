/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:17:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.FusionCategory.Finiteness.TensorFunctors
public import CatLib.Models.FiniteVectorSpaces.Fusion
public import CatLib.TensorCategory.FiberFunctor

/-!
# Finiteness of fiber functors

A fiber functor takes values in `ModuleCat k`, while the fusion category of
finite-dimensional vector spaces is `FGModuleCat k`. Corestriction preserves
the tensorators, so monoidal isomorphisms of corestrictions induce monoidal
isomorphisms of the original functors.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.31.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]
    {ι : Type*} (T : ι → C ⥤ ModuleCat.{w} k) [∀ i, (T i).Monoidal]

/-- Finitely many monoidal isomorphism classes suffice to cover any family
of linear additive tensor functors `Tᵢ : C ⥤ ModuleCat k` with
`dimₖ Tᵢ(X) < ∞` for every `i` and `X`. -/
theorem finite_vectorSpaceTensorFunctors [∀ i, (T i).Additive] [∀ i, (T i).Linear k]
    (h : ∀ i X, FiniteDimensional k ((T i).obj X)) :
    ∃ s : Finset ι, ∀ i, ∃ j ∈ s, ∃ e : T i ≅ T j, e.hom.IsMonoidal := by
  let P := ModuleCat.isFG.{w} k
  let L (i : ι) : C ⥤ FGModuleCat.{w} k := P.lift (T i) (h i)
  let : ∀ i, (L i).Monoidal := fun i => monoidalLift P (T i) (h i)
  let : ∀ i, (L i).Additive := fun i => inferInstanceAs (P.lift (T i) (h i)).Additive
  let : ∀ i, (L i).Linear k := fun i =>
    ⟨fun f r => P.hom_ext ((T i).map_smul r f)⟩
  obtain ⟨s, hs⟩ := finite_tensorFunctors k L
  refine ⟨s, fun i => ?_⟩
  obtain ⟨j, hj, e, he⟩ := hs i
  let a : T i ≅ T j := Functor.isoWhiskerRight e P.ι
  exact ⟨j, hj, a, {
    unit := congrArg P.ι.map (NatTrans.IsMonoidal.unit (τ := e.hom))
    tensor := fun X Y => congrArg P.ι.map (NatTrans.IsMonoidal.tensor (τ := e.hom) X Y) }⟩

/-- **Finiteness of fiber functors.** Any family of fiber functors on a fusion
category admits a finite set of representatives up to monoidal natural
isomorphism `Tᵢ ≅ Tⱼ`. The representatives are drawn from the given family. -/
theorem finite_fiberFunctors (h : ∀ i, IsFiberFunctor k (T i)) :
    ∃ s : Finset ι, ∀ i, ∃ j ∈ s, ∃ e : T i ≅ T j, e.hom.IsMonoidal := by
  let : ∀ i, (T i).Linear k := fun i => (h i).linear
  let : ∀ i, (T i).Additive := fun i => by
    let := (h i).preservesFiniteLimits
    exact Functor.additive_of_preserves_binary_products _
  exact finite_vectorSpaceTensorFunctors k T fun i => (h i).finite

/-- If distinct indices give monoidally nonisomorphic fiber functors, then
the indexing type `ι` is finite. -/
theorem finite_of_pairwise_fiberFunctors (h : ∀ i, IsFiberFunctor k (T i))
    (hinj : ∀ i j, (e : T i ≅ T j) → e.hom.IsMonoidal → i = j) : Finite ι := by
  obtain ⟨s, hs⟩ := finite_fiberFunctors k T h
  apply Finite.of_surjective (fun j : s => j.val)
  intro i
  obtain ⟨j, hj, e, he⟩ := hs i
  exact ⟨⟨j, hj⟩, (hinj i j e he).symm⟩

end CatLib
