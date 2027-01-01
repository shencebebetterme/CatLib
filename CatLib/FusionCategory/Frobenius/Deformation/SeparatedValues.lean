/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:50:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ClosedPointTest

/-! # Bounding the values of an adic function by simultaneous samples
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Filter Topology
variable {X K R : Type} [TopologicalSpace X] [Field K] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra R K] {f : X → K}

theorem Bounded.separate (b : Bounded R f) {d : ℕ} {v : Fin d → X}
    (inj : Injective (f ∘ v)) : ∀ᶠ y in 𝓝 v, Injective (f ∘ y) := by
  simp only [Injective,eventually_all]
  intro i j
  by_cases h : i = j
  · exact Eventually.of_forall (fun _ _ => h)
  have e : IsClosed {y : Fin d → X | f (y i) = f (y j)} := by
    simpa only [neg_one_mul,← sub_eq_add_neg,sub_eq_zero] using
      ((b.comp (continuous_apply i)).add
        ((Bounded.constant R (-1 : K)).mul (b.comp (continuous_apply j)))).closed 0
  exact (e.isOpen_compl.eventually_mem (show v ∈ _ from fun a => h (inj a))).mono
    fun _ m a => (m a).elim

def UniformValues {H : Type} (P : ℕ → Set H) : Prop :=
  ∃ b : ℕ, ∀ m, ∃ S : Finset H, S.card ≤ b ∧ P m ⊆ (S : Set H)

theorem Bounded.finite_samples {G : Type} {j : G → X} (b : Bounded R f)
    {P : ℕ → Set K} (w : UniformValues P)
    (h : ∀ (d : ℕ) (g : Fin d → G) (U : Set (Fin d → X)), U ∈ 𝓝 (j ∘ g) →
      ∃ m, ∃ y ∈ U, ∀ i, f (y i) ∈ P m) :
    (range (f ∘ j)).Finite := by
  by_contra a
  have : Infinite (range (f ∘ j)) := infinite_coe_iff.mpr a
  obtain ⟨n,s⟩ := w
  let z (i : Fin (n+1)) := Infinite.natEmbedding (range (f ∘ j)) i.val
  choose g eq using fun i => (z i).property
  have inj : Injective (f ∘ (j ∘ g)) := by
    intro i r e
    exact Fin.ext (Infinite.natEmbedding _ |>.injective <|
      Subtype.ext ((eq i).symm.trans (e.trans (eq r))))
  obtain ⟨m,y,q,v⟩ := h _ g _ (b.separate inj)
  obtain ⟨S,le,t⟩ := s m
  let u (i) : S := ⟨f (y i),t (v i)⟩
  have l := Fintype.card_le_of_injective u (fun _ _ e => q (congrArg Subtype.val e))
  simp only [Fintype.card_fin,Fintype.card_coe] at l
  omega

end CatLib.Frobenius.Deformation
