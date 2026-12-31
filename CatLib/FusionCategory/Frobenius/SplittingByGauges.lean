/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:38:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChannelActions

/-! # Semisimplicity from a neighbourhood in the associator orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


open FusionMultiplicity FusionMultiplicity.Rules Slots

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {P : N.RigidForm ℂ} {g : N.VertexGauge ℂ}
    {ℓ p n : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {f : FreePair}

open Filter Regular
variable {ρ : Actions I M}

def RegularSplitting (ρ : Actions I M) : Prop :=
  ∀ a b c d, (lhs (ρ a b c d)).IsSemisimpleRepresentation ∧
    (rhs (ρ a b c d)).IsSemisimpleRepresentation

def GoodResidual (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ) (ρ : Actions I M) : Prop :=
  ∀ a b c d, Avoids κ p (lhs (ρ a b c d)) ∧ Avoids κ p (rhs (ρ a b c d))

theorem AtPlace.residual (s : AtPlace κ n ρ) :
    ∃ p : ℕ, p.Prime ∧ ℓ ≠ p ∧ GoodResidual κ p ρ := by
  have e : ∀ᶠ p : ℕ in atTop, ∀ a b c d, p.Prime →
      Avoids κ p (lhs (ρ a b c d)) ∧ Avoids κ p (rhs (ρ a b c d)) := by
    simp only [eventually_all]
    intro a b c d
    have c := s.cont a b c d
    filter_upwards [eventually_avoids (left_continuous c),eventually_avoids (right_continuous c)]
      with p h k q
    exact ⟨h q,k q⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp e
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (max (ℓ+1) b)
  exact ⟨p,hp,ne_of_lt ((le_max_left _ _).trans h : ℓ < p),fun a u c d =>
    hb p ((le_max_right _ _).trans h) a u c d hp⟩

theorem regular_splitting (w : WeightedWord κ p n f) (s : AtPlace κ n ρ)
    (k : GoodResidual κ p ρ) (h : Channels P ρ) (m : MatchesWord P ρ f g) :
    RegularSplitting ρ := by
  have e (a b c d : I) := by
    have i := m.toRight a b c d
    have j := m.toLeft a b c d
    rw [forward_gauge] at i
    rw [reverse_gauge] at j
    obtain ⟨x,y⟩ := h.commutes m a b c d
    exact two_frames (L := left N ℂ a b c d g) (R := right N ℂ a b c d g) w
      (s.cont a b c d) (k a b c d).1 (k a b c d).2 (s.fst a b c d) (s.snd a b c d) x y i j
  have wg : GaugeWeights P g⁻¹ := by
    constructor
    · intro a b c d
      rw [map_inv,map_inv]
      exact (e a b c d).1
    · intro a b c d
      rw [map_inv,map_inv]
      exact (e a b c d).2.1
  intro a b c d
  apply (e a b c d).2.2
  intro X t z u v
  apply wg.no_contraction a b c d (h.le s a b c d t) u
  rwa [map_inv]

def Nearby (P : N.RigidForm ℂ) (ρ : Actions I M) : Prop :=
  ∃ U : Set FreePair, IsOpen U ∧ 1 ∈ U ∧ ∀ f ∈ U, PentagonWord f →
    ∃ g, MatchesWord P ρ f g

/-- All labels use one vertex gauge. The tests on the two translations
give both bounds needed for the specialization of its inverse powers. -/
theorem WeightedPentagons.split (w : WeightedPentagons) (s : AtPlace κ n ρ) (pos : 0 < n)
    (h : Channels P ρ) (r : Nearby P ρ) : RegularSplitting ρ := by
  obtain ⟨p,hp,ne,k⟩ := s.residual
  obtain ⟨U,o,u,b⟩ := r
  obtain ⟨f,hf,v,t⟩ := w ℓ κ p hp ne n pos U o u
  obtain ⟨g,m⟩ := b f hf v
  exact regular_splitting t s k h m


end CatLib.Frobenius.Growth
