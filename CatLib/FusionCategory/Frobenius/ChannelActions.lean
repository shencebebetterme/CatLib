/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:38:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameWeights

/-! # Reading the two adjacent twists in the recoupling matrices -/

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

abbrev Actions (I M : Type) [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] :=
  I → I → I → I → FreePair →* Mat I M ℂ

variable {ρ : Actions I M}

/-- Identity on the unused slots. The two scalar functions record the
eigenvalue minus one in each intermediate channel. -/
structure Channels (P : N.RigidForm ℂ) (ρ : Actions I M) : Prop where
  first_eq : ∀ a b c d, ∃ x : I → ℂ, ρ a b c d first =
    1 + label M x * (forward P.data a b c d * reverse P.data a b c d)
  second_eq : ∀ a b c d, ∃ y : I → ℂ, ρ a b c d second =
    1 + forward P.data a b c d * label M y * reverse P.data a b c d

structure AtPlace (κ : ℂ ≃+* PadicAlgCl ℓ) (n : ℕ) (ρ : Actions I M) : Prop where
  cont : ∀ a b c d, PlaceContinuous κ.toRingHom (ρ a b c d)
  fst : ∀ a b c d, ρ a b c d first ^ n = 1
  snd : ∀ a b c d, ρ a b c d second ^ n = 1

structure MatchesWord (P : N.RigidForm ℂ) (ρ : Actions I M) (f : FreePair)
    (g : N.VertexGauge ℂ) : Prop where
  toRight : ∀ a b c d, forward (g • P.data) a b c d = ρ a b c d f⁻¹ * forward P.data a b c d
  toLeft : ∀ a b c d, reverse (g • P.data) a b c d = reverse P.data a b c d * ρ a b c d f

theorem left_support (A : N.Recoupling ℂ) (a b c d : I) :
    forward A a b c d * reverse A a b c d =
      Matrix.diagonal (fun x => if N.leftValid a b c d x then 1 else 0) := by
  ext x y
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  exact (A.rows _ _ _ _ x y).trans (by rw [ite_and])

theorem left_mask (A : N.Recoupling ℂ) (g : N.VertexGauge ℂ) (a b c d : I) :
    Commute (left N ℂ a b c d g).val (forward A a b c d * reverse A a b c d) := by
  let L := left N ℂ a b c d g
  let R := right N ℂ a b c d g
  have e : changeBasis L L (forward A a b c d * reverse A a b c d) =
      forward A a b c d * reverse A a b c d := by
    rw [← changeBasis_comp L R L]
    rw [show changeBasis L R _ = _ from (forward_gauge A a b c d g).symm,
      show changeBasis R L _ = _ from (reverse_gauge A a b c d g).symm]
    rw [left_support,left_support]
  rw [Commute,SemiconjBy,← changeBasis_intertwines L L,e]

theorem Channels.commutes (h : Channels P ρ) (t : MatchesWord P ρ f g) (a b c d : I) :
    Commute (left N ℂ a b c d g).val (ρ a b c d first) ∧
    Commute (ρ a b c d f * (left N ℂ a b c d g).val) (ρ a b c d second) := by
  obtain ⟨x,hx⟩ := h.first_eq a b c d
  obtain ⟨y,hy⟩ := h.second_eq a b c d
  rw [hx,hy]
  refine ⟨(Commute.one_right _).add_right (Commute.mul_right ?_ (left_mask _ _ _ _ _ _)),
    (Commute.one_right _).add_right ?_⟩
  · exact diagonal_blocks (fun i => (N.leftGauge ℂ a b c d i g).val) x
  have i := t.toRight a b c d
  have j := t.toLeft a b c d
  rw [forward_gauge] at i
  rw [reverse_gauge] at j
  exact Regular.right_commutes (R := right N ℂ a b c d g)
    (diagonal_blocks (fun k => (N.rightGauge ℂ a b c d k g).val) y) i j

theorem Channels.le (h : Channels P ρ) (s : AtPlace κ n ρ) (a b c d : I) :
    imageAlgebra (ρ a b c d) ≤ Algebra.adjoin ℂ (channels P.data a b c d) := by
  obtain ⟨x,hx⟩ := h.first_eq a b c d
  obtain ⟨y,hy⟩ := h.second_eq a b c d
  let D := Algebra.adjoin ℂ (channels P.data a b c d)
  have m (z : I → ℂ) : forward P.data a b c d * label M z * reverse P.data a b c d ∈ D :=
    Algebra.subset_adjoin (.inr ⟨z,rfl⟩)
  have r := m (fun _ => 1)
  rw [show label M (fun _ : I => (1 : ℂ)) = 1 from Matrix.diagonal_one,mul_one] at r
  apply Regular.generated (s.cont _ _ _ _)
  · rw [hx]
    exact D.add_mem D.one_mem (D.mul_mem (Algebra.subset_adjoin (.inl ⟨x,rfl⟩)) r)
  rw [hy]
  exact D.add_mem D.one_mem (m y)


end CatLib.Frobenius.Growth
