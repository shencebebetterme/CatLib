/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:27:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanBoundary

/-! # Boundary detection at all finite monodromy levels -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology External Hodge
variable {n a b c d r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {S : FourForms V r}

open Disk.Cuts
variable {A : Finset ℕ} {G H : Type} [Group G] [Group H]

theorem same_image_irreducible {σ : Representation ℂ G V} {τ : Representation ℂ H V}
    (irr : σ.IsIrreducible) (same : Set.range τ = Set.range σ) : τ.IsIrreducible := by
  have : Nontrivial (Subrepresentation τ) := by
    refine ⟨⊥,⊤,fun e => ?_⟩
    have v := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top (α := Subrepresentation σ) (Subrepresentation.ext v)
  constructor
  intro L
  let K : Subrepresentation σ :=
    ⟨L.toSubmodule,by
      intro g
      obtain ⟨h,t⟩ := same.ge (Set.mem_range_self g)
      rw [← t]
      exact L.apply_mem_toSubmodule _⟩
  rcases eq_bot_or_eq_top K with e|e
  · have v := congrArg Subrepresentation.toSubmodule e
    exact Or.inl (Subrepresentation.ext v)
  have v := congrArg Subrepresentation.toSubmodule e
  exact Or.inr (Subrepresentation.ext v)

theorem simple_finite_boundary (a : WeightedOrdered r A.card) (hr : 0 < r)
    (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible) (h : (Set.range B.ρ).Finite) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B :=
  joint_of_fans ok size B irr fun _ same => finite_fan a hr (same.symm ▸ h)

theorem finite_subsystem {B C : Rep.{0} ℂ G}
    (h : (Set.range B.ρ).Finite) (i : C →ₗ[ℂ] B) (e : Injective i)
    (a : ∀ g x, i (C.ρ g x) = B.ρ g (i x)) : (Set.range C.ρ).Finite := by
  let F (t : End ℂ C) := i.comp t
  have m : F '' Set.range C.ρ ⊆ (fun t : End ℂ B => t.comp i) '' Set.range B.ρ := by
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨_,Set.mem_range_self g,LinearMap.ext fun x => (a g x).symm⟩
  exact ((h.image _).subset m).of_finite_image fun t _ s _ d =>
    LinearMap.ext fun x => e (LinearMap.congr_fun d x)

/-- No rank, sparsity, or irreducibility assumptions. -/
theorem finite_boundary (a : WeightedOrdered r A.card) (hr : 0 < r)
    (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (h : (Set.range B.ρ).Finite) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B :=
  joint_of_simple_subrepresentations _ B
    (RepresentationTheory.semisimple_of_finite_image _ h) fun C _ irr i e w =>
      simple_finite_boundary a hr ok size C irr (finite_subsystem h i e w)

/-- The remaining input can be taken on the full ordered sphere alone,
and only on systems which fail to be prepared at every place. -/
def ExceptionalFans (m r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (Ordered r m) V), τ.IsIrreducible →
      (Set.range τ).Infinite →
      (∀ ℓ [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ), ¬ Prepared κ τ) → FanDetection τ

theorem ExceptionalFans.joint (h : ExceptionalFans A.card r) (a : WeightedOrdered r A.card)
    (hr : 0 < r) (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B := by
  apply joint_of_fans ok size B irr
  intro τ same
  by_cases finite : (Set.range τ).Finite
  · exact finite_fan a hr finite
  by_cases e : ∃ ℓ, ∃ _ : Fact ℓ.Prime, ∃ κ : ℂ ≃+* PadicAlgCl ℓ, Prepared κ τ
  · obtain ⟨ℓ,_,κ,t⟩ := e
    exact t.fan a hr
  exact h _ τ (same_image_irreducible irr same) finite
    (fun ℓ inst κ t => e ⟨ℓ,inst,κ,t⟩)

theorem ordered_boundary_of_exceptional (a : ∀ m, 5 ≤ m → m ≤ n → WeightedOrdered r m)
    (hr : 0 < r) (h : ∀ m, 5 ≤ m → m ≤ n → ExceptionalFans m r) :
    OrderedBoundaryAt n r := by
  apply orderedBoundaryAt_iff_simple.mpr
  intro A ok size B _ irr _
  have k := Finset.card_le_card ok
  rw [Nat.card_Icc] at k
  exact (h _ size (by omega)).joint (a _ size (by omega)) hr ok size B irr

theorem remaining_of_exceptional (a : ∀ m, 6 ≤ m → m ≤ n → WeightedOrdered r m)
    (hr : 0 < r) (h : ∀ m, 6 ≤ m → m ≤ n → ExceptionalFans m r) :
    RemainingBoundary n r := by
  intro A ok size B _ irr _ _ _ _ _ _ _ _ _ _ _
  have k := Finset.card_le_card ok
  rw [Nat.card_Icc] at k
  exact (h _ size (by omega)).joint (a _ size (by omega)) hr ok (by omega) B irr

end Association

end CatLib.Frobenius.Growth
