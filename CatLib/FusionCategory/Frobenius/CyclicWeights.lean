/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:15:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleRadii

/-! # Nonnegative weights of cyclic systems and geometric splitting

Only the sign on simple arithmetic factors and the absence of invariant
first cohomology for weights at most zero are needed. In particular there
is no semisimplicity assumption on the arithmetic Frobenius.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Companion.Diagonal

variable {A B V L : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [AddCommGroup V] [Module ℂ V]
  [NormedField L] {κ : ℂ →+* L} {i : B →* A} {ρ : Representation ℂ A V}

variable {S : Set A} {t a : A} {N : NormalInclusion i}

private theorem induction (sg : SameSign κ S) (gap : Vanish N κ t)
    (ht : t ∈ S) (ha : a ∈ S) (n : ℕ) :
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      {σ : Representation ℂ A W}, finrank ℂ W ≤ n → PlaceContinuous κ σ →
      (Cyclic i σ a → ∀ y ∈ S, Lower σ y) ∧
      (PureAt σ a → (∀ y ∈ S, PureAt σ y) ∧ (pull σ i).IsSemisimpleRepresentation) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ σ dim c
    cases subsingleton_or_nontrivial W
    · have empty (g : A) (z) (hz : z ∈ (σ g).charpoly.roots) : False := by
        obtain ⟨x,hx⟩ := ((root_iff _ _).mp hz).exists_hasEigenvector
        exact hx.2 (Subsingleton.elim _ _)
      refine ⟨fun _ y _ z hz => (empty y z hz).elim,
        fun _ => ⟨fun y _ z hz => (empty y z hz).elim,?_⟩⟩
      apply semisimple_of_trace_separates
      exact fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨P,Q,d,h,p,q,s⟩ := atom σ
    have u : PlaceContinuous κ (inside d σ h) := c.map (projectEnd d)
    have w : PlaceContinuous κ (outside d σ h) := c.map (projectEnd d.symm)
    obtain ⟨low,pure⟩ := ih _ ((Submodule.finrank_lt q).trans_le dim) le_rfl w
    constructor
    · intro k y hy
      have l := low (quotient_cyclic d σ h k)
      rcases sg u s with b|b
      · exact (p (cyclic_excludes d σ h c gap k (l _ ha) (l _ ht) (b _ ha)
          (fun z hz => (b t ht z hz).le))).elim
      intro z hz
      rw [roots_of_character_sum (block_character d σ h)] at hz
      exact (Multiset.mem_add.mp hz).elim ((b _ hy).1 z) (l _ hy z)
    intro k
    obtain ⟨f,g⟩ := k.split (block_character d σ h)
    have x := sg.pure u s ha f
    obtain ⟨y,j⟩ := pure g
    refine ⟨?_,merge d σ h c gap (fun z hz => (y t ht z hz).ge)
      (fun z hz => (x t ht z hz).le) ?_ j⟩
    · intro r hr z hz
      rw [roots_of_character_sum (block_character d σ h)] at hz
      exact (Multiset.mem_add.mp hz).elim (x _ hr z) (y _ hr z)
    have := N.normal
    exact simple_restriction i s

variable [FiniteDimensional ℂ V]

theorem cyclic_lower (sg : SameSign κ S) (gap : Vanish N κ t)
    (ht : t ∈ S) (ha : a ∈ S) (c : PlaceContinuous κ ρ)
    (k : Cyclic i ρ a) : ∀ y ∈ S, Lower ρ y :=
  (induction sg gap ht ha _ le_rfl c).1 k

theorem geometric_splitting (sg : SameSign κ S) (gap : Vanish N κ t)
    (ht : t ∈ S) (ha : a ∈ S) (c : PlaceContinuous κ ρ)
    (k : PureAt ρ a) : (pull ρ i).IsSemisimpleRepresentation :=
  ((induction sg gap ht ha _ le_rfl c).2 k).2

theorem cyclic_splitting (sg : SameSign κ S) (gap : Vanish N κ t)
    (ht : t ∈ S) (ha : a ∈ S) (c : PlaceContinuous κ ρ)
    (k : Cyclic i ρ a) (u : Upper ρ a) : (pull ρ i).IsSemisimpleRepresentation :=
  geometric_splitting sg gap ht ha c
    (fun z hz => le_antisymm (u z hz) (cyclic_lower sg gap ht ha c k a ha z hz))

end CatLib.Frobenius.External.Companion.Weights
