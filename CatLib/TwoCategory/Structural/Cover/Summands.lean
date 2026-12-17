/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:38:01 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Cover.Comparison

/-! # Simple summand inclusions and the unit line of a cover

We prove simplicity on 1-cells by projecting 2-endomorphisms to the
unique nonzero coordinate. This gives a direct-sum version of the
connectedness criterion and a simple inclusion over the identity lift
of each finite cover.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
universe u
set_option backward.isDefEq.respectTransparency false

section
variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] {X Y : B} {ι : Type*} {D : ι → B}

include k in
/-- It suffices for a single projection to be simple when all the
remaining projections vanish. -/
theorem ProductCone.simple_of_projection (s : ProductCone D Y)
    (f : X ⟶ Y) (i : ι) (h : Simple (f ≫ s.π i))
    (hz : ∀ j, i ≠ j → IsZero (f ≫ s.π j)) : Simple f := by
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  let := LocallyFiniteSemisimple.finite (k := k) X (D i)
  let L := (postcomp X (s.π i)).mapLinearMap k (X := f) (Y := f)
  have inj : Function.Injective L := by
    intro a b hab
    apply s.hom_ext
    intro j
    by_cases e : i = j
    · subst j
      exact hab
    · exact (hz j e).eq_of_src _ _
  have ne : ¬ IsZero f := fun z =>
    Simple.not_isZero (f ≫ s.π i) ((postcomp X (s.π i)).map_isZero z)
  let : Nontrivial (f ⟶ f) := ⟨𝟙 f, 0, mt (IsZero.iff_id_eq_zero f).mpr ne⟩
  apply (LocallyFiniteSemisimple.semisimple (k := k) f).simple_of_end_finrank_one k
  exact Nat.le_antisymm ((LinearMap.finrank_le_finrank_of_injective inj).trans_eq
    (finrank_endomorphism_simple_eq_one k (f ≫ s.π i))) Module.finrank_pos

include k in
theorem DirectSum.simple_inclusion (s : DirectSum D Y)
    (i : ι) [SimpleObject (D i)] : Simple (s.ι₀ i) :=
  s.toProductCone.simple_of_projection k _ i (Simple.of_iso (s.diagonal i)) (s.offDiagonal i)

end

namespace Structural

/-- A single summand of a decomposition projects identically to its
own coordinate and to zero elsewhere. We allow an isomorphic inclusion. -/
def IsSummand {B : Type*} [Bicategory B] {X Y : B} (f : X ⟶ Y) : Prop :=
  ∃ (n : ℕ) (i : Fin n) (D : Fin n → B) (s : DirectSum D Y)
    (h : D i = X), Nonempty ((h ▸ s.ι₀ i : X ⟶ Y) ≅ f)

theorem IsSummand.simple {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] {X Y : B} [SimpleObject X] {f : X ⟶ Y}
    (h : IsSummand f) : Simple f := by
  obtain ⟨_, i, _, s, rfl, ⟨e⟩⟩ := h
  let := s.simple_inclusion k i
  exact Simple.of_iso e.symm

/-- The geometric form of the criterion. It is enough to recognize
the adjunction unit as a direct summand inclusion on each simple object.
This does not require a simplicity assumption on the free objects. -/
theorem connected_of_summands {B D : Type*} [Bicategory B] [Bicategory D]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : D, Abelian (X ⟶ Y)]
    (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [∀ X Y : D, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [HasAdjoints B]
    [LocallyFiniteSemisimple k D] [HasAdjoints D]
    (sums : HasFiniteSums B) (dec : HasSimpleDecompositions B)
    (F : B → D) (U : Pseudofunctor D B) [∀ Y : D, (U.mapFunctor Y Y).Faithful]
    (adj : ∀ X Y, (F X ⟶ Y) ≌ (X ⟶ U.obj Y))
    (unit : ∀ X, SimpleObject X → IsSummand ((adj X (F X)).functor.obj (𝟙 (F X))))
    (A : D) [SimpleObject A] (support : Generates (U.obj A)) : Connected D :=
  (connected_iff F U adj (fun X sx => (unit X sx).simple k) k sums dec A).mpr support

namespace Resolution
open GradedTwoVect
variable {G k : Type u} [Group G] [Field k] [IsAlgClosed k]
    {π : G → G → G → G → kˣ} (R : Resolution π)

/-- Choose a direct sum of homogeneous lines indexed by lifts. -/
def decomposition :
    DirectSum (fun i => delta k (R.p (order R.E i))) R.graded := by
  classical
  let := Fintype.ofFinite R.E
  apply Nonempty.some
  apply (directSum_iff_rank _ _).mpr
  intro g
  rw [Equiv.sum_comp (order R.E) (fun a => rank (delta k (R.p a)) g)]
  change TwoVect.rank (TwoVect.graded k (R.Fibre g)) = _
  rw [TwoVect.rank_graded, Nat.card_eq_fintype_card]
  simp [Fibre, rank_delta, eq_comm, Fintype.card_subtype]

/-- Lift the line indexed by a specific covering group element. -/
def line (a : R.E) : delta k (R.p a) ⟶ R.graded :=
  (show delta k (R.p (order R.E ((order R.E).symm a))) = delta k (R.p a)
    by simp) ▸ R.decomposition.ι₀ ((order R.E).symm a)

theorem line_summand (a : R.E) : IsSummand (R.line a) :=
  ⟨_,(order R.E).symm a,_,R.decomposition, by simp, ⟨Iso.refl _⟩⟩

theorem line_simple (a : R.E) : Simple (R.line a) := by
  let := Finite.of_surjective _ R.onto
  let := simple_delta k (R.p a)
  exact (R.line_summand a).simple k

end Resolution
end Structural
end CatLib.TwoCategory
