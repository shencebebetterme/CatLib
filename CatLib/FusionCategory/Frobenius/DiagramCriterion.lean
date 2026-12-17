/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:47:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionWiring
public import CatLib.FusionCategory.Frobenius.TensorStages

/-! # Reducing the mixed tensor tests to connected closed diagrams

Remove the explicit inverse-pairing factors at the atoms. The only
new factors required in a closed diagram are those at internal loops.
The graph reduction recovers every permutation test with repetitions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open PlacePermutation
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {I V : Type} [Fintype I] [Fintype V] {k : Type} [Field k]
    {d : I → ℕ}

variable {p q : V → I → ℕ} (X : ∀ a, Mixed d (p a) (q a) k)
    (h : total q = total p) (σ : Perms (total p)) (δ : k) (w : AbsoluteValue k ℝ≥0)

def normalized (a : V) : Table (Values d (total p)) k :=
  (δ ^ ((∑ i, p a i) - 1))⁻¹ • factor X h σ a

def vertices : Atoms (Values d (total p)) k :=
  fun O I f => ∃ a, O = output p a ∧ I = input h σ a ∧ f = normalized X h σ δ a

theorem factor_scaled (hd : δ ≠ 0) (a : V) :
    Scaled (vertices X h σ δ) δ w (output p a) (input h σ a) (factor X h σ a) := by
  refine ⟨normalized X h σ δ a, Diagram.atom ⟨a,rfl,rfl,rfl⟩
    (Supported.scale (supported X h σ a) _),?_⟩
  rw [output,incident_card,normalized,smul_inv_smul₀ (pow_ne_zero _ hd)]

variable [IsAlgClosed k] [CharZero k]

theorem pair_le (hc : Closed (vertices X h σ δ) δ w)
    (hw : IsNonarchimedean w) (hd : δ ≠ 0) (hi : w δ ≤ 1) :
    w (pair X (h.symm ▸ tensorOp k d σ)) ≤ 1 := by
  rw [pair_wire X h σ]
  exact graph_le hc hw hd hi (incident_own p (fun _ => Equiv.refl _))
    (incident_own q (wire h σ)) (fun a _ => factor_scaled X h σ δ w hd a)

variable {S : Type} {P Q : S → I → ℕ} (x : Entry d P Q → k)

def ClosedTests :=
  ∀ r : ℕ, 0 < r → ∀ s : Fin r → S, ∀ h : total (Q ∘ s) = total (P ∘ s),
    ∀ σ : Perms (total (P ∘ s)),
      Closed (vertices (p := P ∘ s) (q := Q ∘ s) (fun j => part x (s j)) h σ δ) δ w

theorem contractions_of_closed [Fintype S] [DecidableEq S]
    (hw : IsNonarchimedean w) (hd : δ ≠ 0) (hi : w δ ≤ 1)
    (hc : ClosedTests δ w x) : Contractions w x :=
  fun r hr s h σ => pair_le (p := P ∘ s) (q := Q ∘ s) (fun j => part x (s j)) h σ δ w
    (hc r hr s h σ) hw hd hi

end CatLib.Frobenius.Contraction

namespace CatLib.Frobenius.LocalTensor
open Contraction
open scoped NNReal Classical

variable {I S k : Type} [Field k] {d : I → ℕ}
    (A : S → LocalTensor d k) (δ : k) (w : AbsoluteValue k ℝ≥0)

def DiagramBounds := ∀ s : Finset S, ClosedTests δ w (packed A s)

theorem contraction_bounds [IsAlgClosed k] [CharZero k]
    (hw : IsNonarchimedean w) (hd : δ ≠ 0) (hi : w δ ≤ 1)
    (h : DiagramBounds A δ w) : ContractionBounds A w :=
  fun s => contractions_of_closed δ w (packed A s) hw hd hi (h s)

end CatLib.Frobenius.LocalTensor
