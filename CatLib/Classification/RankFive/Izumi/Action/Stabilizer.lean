/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:35:46 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Harmonic
public import CatLib.Classification.RankFive.Izumi.Action.CoreEquation
public import CatLib.Classification.RankFive.Izumi.Action.Sufficiency
public import CatLib.Classification.RankFive.Izumi.Action.Translation
public import CatLib.Classification.RankFive.Izumi.Action.Scalars
public import CatLib.Classification.RankFive.Izumi.Action.ScalarChange

/-! # The full stabilizer after changing the four line isomorphisms

Every normalized symmetry acts only on the copy index. Conversely every
orthogonal copy matrix preserving the distinguished quartic block acts on
all recoupling coefficients, including all their scalar conjugates.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Harmonic Galois
variable {u : Gauge} {U : Mat}

theorem SingleBlock.fixes_of_core (s : SingleBlock u (block U)) (h : Symmetry U) :
    Fixes u := by
  refine s.fixes s.left_action s.middle_action s.right_action s.turn
    (s.incoming h.1) (s.outgoing h.1) ?_
  intro i j k l
  obtain ⟨i,a,rfl⟩ : ∃ i' a, i = slot i' a := ⟨_,_,(slot_surj _).symm⟩
  obtain ⟨j,b,rfl⟩ : ∃ j' b, j = slot j' b := ⟨_,_,(slot_surj _).symm⟩
  obtain ⟨k,c,rfl⟩ : ∃ k' c, k = slot k' c := ⟨_,_,(slot_surj _).symm⟩
  obtain ⟨l,d,rfl⟩ : ∃ l' d, l = slot l' d := ⟨_,_,(slot_surj _).symm⟩
  exact (s.core_equation i j k l a b c d).mpr (congrArg _ (h.2 _ a b c d))

theorem Normalized.symmetry (n : Normalized u) (h : Fixes u) :
    ∃ U : Mat, Symmetry U ∧ SingleBlock u (block U) := by
  have s : SingleBlock u (vertex u 3 3 3) := ⟨rfl,n.trivial h⟩
  obtain ⟨U,e⟩ := s.exists_block h
  rw [e] at s
  exact ⟨U,⟨s.orthogonal h,preserves_all (s.orthogonal h) (s.core_one h)⟩,s⟩

variable (σ : ℂ ≃+* ℂ)

theorem transport_to_symmetry (h : u • coefficients .six σ = coefficients .six σ) :
    ∃ (s : Scales) (U : Mat), Symmetry U ∧ SingleBlock (s.gauge * u) (block (U.map σ)) := by
  obtain ⟨s,n⟩ := normalize u
  have p : (s.gauge * u) • coefficients .six σ = coefficients .six σ := by
    rw [mul_smul,h,s.recoupling]
  obtain ⟨U,hu,g⟩ := (n.map σ.symm).symmetry (fixes_back σ p)
  exact ⟨s,U,hu,block_back σ g⟩

theorem transport_from_symmetry (h : Symmetry U) :
    ∃ u : Gauge, u • coefficients .six σ = coefficients .six σ ∧
      SingleBlock u (block (U.map σ)) := by
  obtain ⟨u,s⟩ := gauge_of_block (block U) (block_orthogonal U h.1)
  exact ⟨_,(s.fixes_of_core h).forward σ,s.forward σ⟩

end CatLib.IzumiXu.Action
