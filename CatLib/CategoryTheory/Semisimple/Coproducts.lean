/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.Compatible
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Logic.Small.Basic

/-! # Simple summands of a coproduct

The pairwise orthogonal idempotents of a coproduct with nonzero summands
bound the size of its index set by the size of an endomorphism space.
For finite sums the same bicone also recovers the biproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits

universe w v u
variable {C : Type u} [Category.{v} C]

section
variable [HasZeroMorphisms C] {ι : Type w} {S : ι → C}

/-- A bicone with nonzero summands gives distinct idempotents, even if
the summands themselves are all isomorphic. -/
theorem summand_idempotent_injective (b : Bicone S) (ne : ∀ i, ¬ IsZero (S i)) :
    Function.Injective fun i => b.π i ≫ b.ι i := by
  intro i j e
  by_contra h
  apply ne i
  rw [IsZero.iff_id_eq_zero]
  have eq := congrArg (fun f => b.ι i ≫ f ≫ b.π i) e
  simpa only [Category.assoc, bicone_ι_π_self, bicone_ι_π_ne b (Ne.symm h),
    Category.comp_id, comp_zero] using eq

/-- No smallness hypothesis on the ambient category is needed. -/
theorem small_of_cofan {c : Cofan S} (hc : IsColimit c) (ne : ∀ i, ¬ IsZero (S i)) :
    Small.{v} ι :=
  small_of_injective (summand_idempotent_injective (Bicone.ofColimitCocone hc) ne)

/-- A coproduct of simples can always be indexed in the hom universe. -/
theorem exists_cofan_simple_of_isColimit {c : Cofan S} (hc : IsColimit c)
    (hS : ∀ i, Simple (S i)) {X : C} (e : X ≅ c.pt) :
    ∃ (κ : Type v) (T : κ → C) (d : Cofan T),
      (∀ k, Simple (T k)) ∧ Nonempty (IsColimit d) ∧ Nonempty (X ≅ d.pt) := by
  have := small_of_cofan hc fun i => by
    have := hS i
    exact Simple.not_isZero _
  exact ⟨Shrink.{v} ι, fun k => S ((equivShrink ι).symm k),
    Cofan.mk c.pt fun k => c.inj ((equivShrink ι).symm k), fun k => hS _,
    ⟨Cofan.isColimitEquivOfEquiv (equivShrink ι).symm c hc⟩, ⟨e⟩⟩

/-- A finite biproduct of simples gives a coproduct in any index universe. -/
theorem HasSimpleBiproduct.exists_cofan {X : C} (h : HasSimpleBiproduct X) :
    ∃ (ι : Type w) (_ : Fintype ι) (S : ι → C) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  obtain ⟨n,S,b,hs,⟨hb⟩,e⟩ := h
  let σ : ULift.{w} (Fin n) ≃ Fin n := Equiv.ulift
  exact ⟨_, inferInstance, S ∘ σ, (b.whisker σ).toCocone, fun i => hs (σ i),
    ⟨((b.whiskerIsBilimitIff σ).2 hb).isColimit⟩, e⟩

end

/-- In a preadditive category a finite coproduct of simples is semisimple.
Only the given coproduct has to exist. -/
theorem HasSimpleBiproduct.of_cofan [Preadditive C] {ι : Type w} [Finite ι]
    {S : ι → C} {c : Cofan S} (hc : IsColimit c) (hS : ∀ i, Simple (S i))
    {X : C} (e : X ≅ c.pt) : HasSimpleBiproduct X := by
  let := Fintype.ofFinite ι
  let b := Bicone.ofColimitCocone hc
  let σ := (Fintype.equivFin ι).symm
  exact ⟨_, S ∘ σ, b.whisker σ, fun i => hS (σ i),
    ⟨(b.whiskerIsBilimitIff σ).2 (biconeIsBilimitOfColimitCoconeOfIsColimit hc)⟩, ⟨e⟩⟩

end CatLib
