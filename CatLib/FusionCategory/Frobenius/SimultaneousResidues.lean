/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:17:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedEvaluations
public import CatLib.FusionCategory.Frobenius.EvaluationParameters
import Mathlib.Combinatorics.Pigeonhole

/-! # A single lift of Frobenius at many points of a line

A bounded quotient supplies a lift acting correctly on a sufficiently
large subset. Descent of the evaluation spaces forces the same lift to
act correctly on the entire sample.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Filter
variable {K E B W : Type} [Field K] [Field E] [Algebra K E] {p n : ℕ}
    {x : E} {b : B → K} {I : Type}
    {M : Marked E W p n x b} {a : I → K}

/-- This condition only concerns subspaces of a fixed coordinate space,
independently of the covers being tested. -/
def Control (p n : ℕ) (b : B → K) (a : I → K) (φ : K →+* K) : Prop :=
  (∀ i, φ (a i) = a i) ∧ (∀ j, φ (b j) = b j) ∧
    ∀ U, Equations p (update (B := B) (n := n)) (fun j i => a i - b j) U →
      Preserves (U (maxTable B n)) φ

theorem control [Finite I] [Finite B] [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    {T : Type} {u : Ultrafilter T} {h : T → K →+* K}
    (A : Subfield (Germ (u : Filter T) K)) (cl : IsAlgClosed A)
    (fix : ∀ z ∈ A, lift h z = z) {c : T → B → K} {d : T → I → K}
    (mb : ∀ j, Germ.coeRingHom (u : Filter T) (fun t => c t j) ∈ A)
    (ma : ∀ i, Germ.coeRingHom (u : Filter T) (fun t => d t i) ∈ A) (n : ℕ) :
    ∀ᶠ t in (u : Filter T), Control p n (c t) (d t) (h t) := by
  have uni := uniform_of_parameters (p := p) (a := fun t j i => d t i - c t j)
    A cl fix (fun j i => A.sub_mem (ma i) (mb j)) (update (n := n))
  refine ((eventually_all.mpr (fun i => Germ.coe_eq.mp (show
    Germ.coeRingHom (u : Filter T) (fun t => h t (d t i)) =
      Germ.coeRingHom (u : Filter T) (fun t => d t i) from fix _ (ma i)))).and
    ((eventually_all.mpr (fun j => Germ.coe_eq.mp (show
    Germ.coeRingHom (u : Filter T) (fun t => h t (c t j)) =
      Germ.coeRingHom (u : Filter T) (fun t => c t j) from fix _ (mb j)))).and uni)).mono ?_
  exact fun _ m => ⟨m.1,m.2.1,fun U e => m.2.2 U e _⟩

theorem frequent_value [Fintype I] {Q : Type} [Finite Q] (f : I → Q) {l : ℕ}
    (big : Nat.card Q * l < Nat.card I) :
    ∃ (j : I) (s : Finset I), l < s.card ∧ ∀ i ∈ s, f i = f j := by
  let := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at big
  obtain ⟨q,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f big
  obtain ⟨j,m⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt h)
  exact ⟨j,_,h,fun i v => (Finset.mem_filter.mp v).2.trans (Finset.mem_filter.mp m).2.symm⟩

/-- The same representative works at every sample, modulo the
stabilizers of residue maps on regular functions. -/
theorem Control.simultaneous [Finite I] [Nonempty B] [Fact p.Prime]
    [CharP K p] [CharP E p] [PerfectRing K p] {φ : K →+* K}
    (ctrl : Control p n b a φ) (S : Samples M a)
    (ex : ∀ c : K, ∀ z : E, ∃ f : Fin p → E, expand (shift x c) f = z)
    (inf : ∃ j, b j = 0)
    {Q : Type} [Finite Q] (q : I → Q) (σ : I → E →+* E)
    (fix : ∀ j, σ j x = x)
    (stable : ∀ j h, ∀ f ∈ M.level h, σ j f ∈ M.level h)
    (act : ∀ i j, q i = q j → ∀ f ∈ M.level n, S.ev (σ j f) i = φ (S.ev f i))
    {l : ℕ} (big : Nat.card Q * l < Nat.card I)
    (sep : ∀ s : Finset I, l < s.card → ∀ f ∈ M.level ((p+p)*n),
      ∀ g ∈ M.level ((p+p)*n), (∀ i ∈ s, S.ev f i = S.ev g i) → f = g) :
    ∃ j, ∀ h, ∀ f ∈ M.level h, ∀ i, S.ev (σ j f) i = φ (S.ev f i) := by
  let := Fintype.ofFinite I
  obtain ⟨j,s,big',same⟩ := frequent_value q big
  have se := sep s big'
  have eq := S.equations ex fun _ m _ h e => se _ m _ h (fun i _ => congrFun e i)
  have le := M.mono (Marked.enough (p := p) (n := n))
  exact ⟨j,S.extend_action ex inf ctrl.1 (ctrl.2.2 _ eq) (fix j) (stable j)
    (s := s) (fun f m g k => se f (le m) g (le k))
    (fun f m i h => act i j (same i h) f m)⟩

end CatLib.Frobenius.External.Companion.Evaluation
