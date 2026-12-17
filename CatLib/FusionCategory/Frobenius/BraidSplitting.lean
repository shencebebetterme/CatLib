/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:43:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import CatLib.FusionCategory.Frobenius.SimpleSplitting
public import CatLib.FusionCategory.Frobenius.FiniteSemisimple
public import CatLib.RepresentationTheory.Chevalley

/-! # The ordinary braid group criterion and invariance under reversing crossings -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}

open Boundary Representation
namespace Slots
variable (X S : C)

variable (C) in
def BraidSplitting : Prop :=
  ∀ (X S : C) [Simple S] (n : ℕ), (multiplicities X S n).IsSemisimpleRepresentation

theorem braid_iff_pure : BraidSplitting C ↔ PureSplitting C := by
  constructor
  · intro ss X S _ n
    exact normal_restriction _ _ (ss X S n)
  · intro ss X S _ n
    apply finite_semisimple (endpointPerm n) (endpointPerm n).ker.subtype _ (ss X S n)
    exact fun x hx => ⟨⟨x,hx⟩,rfl⟩

theorem all_braids (ss : BraidSplitting C) (n : ℕ) :
    (multiplicities X S n).IsSemisimpleRepresentation := by
  have h := all_outputs X (endpointPerm n).ker
    (fun Y _ => braid_iff_pure.mp ss X Y n) S
  apply finite_semisimple (endpointPerm n) (endpointPerm n).ker.subtype _ h
  exact fun x hx => ⟨⟨x,hx⟩,rfl⟩

private theorem range_le {G : Type*} [Group G] {ρ σ : GroupOn n →* G}
    (h : ∀ i, ρ (ArtinBraid.generator n i) = (σ (ArtinBraid.generator n i))⁻¹) :
    ρ.range ≤ σ.range := by
  rintro _ ⟨x,rfl⟩
  have gen : x ∈ Subgroup.closure (Set.range (ArtinBraid.generator n)) := by
    rw [ArtinBraid.generator,PresentedGroup.closure_range_of]; trivial
  induction gen using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨_,(map_inv σ (ArtinBraid.generator n i)).trans (h i).symm⟩
  | one => rw [map_one]; exact σ.range.one_mem
  | mul x y _ _ hx hy => rw [map_mul]; exact σ.range.mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact σ.range.inv_mem hx

theorem crossing_reverse (n i : ℕ) (hi : i+1 < n) :
    (@crossing C _ _ (reverseBraiding C) X (𝟙_ C) n i).hom =
      (crossing X (𝟙_ C) n i).inv := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ k =>
        change (α_ _ _ _).hom ≫ _ ◁ (β_ X X).inv ≫ (α_ _ _ _).inv = _
        simp [crossing,lastCrossing]
    | succ i =>
      change (@crossing C _ _ (reverseBraiding C) X (𝟙_ C) n i).hom ▷ X =
        (crossing X (𝟙_ C) n i).inv ▷ X
      rw [ih i (by omega)]

theorem action_reverse (n : ℕ) :
    (@action C _ _ (reverseBraiding C) X (𝟙_ C) n).range =
      (action X (𝟙_ C) n).range := by
  have eq (i : Fin (n-1)) :
      @action C _ _ (reverseBraiding C) X (𝟙_ C) n (ArtinBraid.generator n i) =
        (action X (𝟙_ C) n (ArtinBraid.generator n i))⁻¹ := by
    rw [@action_generator C _ _ (reverseBraiding C) X (𝟙_ C) n i,action_generator]
    exact Aut.ext (Iso.ext (crossing_reverse X n i (by omega)))
  exact le_antisymm (range_le eq) (range_le (fun i => by rw [eq,inv_inv]))

theorem reverse_splitting_at (n : ℕ) (ss : (multiplicities X S n).IsSemisimpleRepresentation) :
    (@multiplicities C _ _ (reverseBraiding C) X S n).IsSemisimpleRepresentation := by
  refine (RepresentationTheory.semisimple_iff_of_span_eq (multiplicities X S n) _
    (congrArg (Submodule.span ℂ) ?_)).mp ss
  have e := congrArg (fun P : Subgroup (Aut (BraidPadding.word X n)) =>
    (fun u : Aut (BraidPadding.word X n) => Linear.rightComp ℂ S u.asIso.hom) ''
      (P : Set (Aut (BraidPadding.word X n)))) (action_reverse X n)
  simp only [MonoidHom.coe_range,← Set.range_comp] at e
  exact e.symm

theorem reverse_splitting (ss : BraidSplitting C) :
    @BraidSplitting C _ _ (reverseBraiding C) :=
  fun X S _ n => reverse_splitting_at X S n (ss X S n)

end Slots
end CatLib.Frobenius.Disk
