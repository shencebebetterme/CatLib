/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Basic.
-/
module

public import CatLib.BraidGroup.Laws
public import CatLib.CategoryTheory.Monoidal.Braid.Juxtaposition

@[expose] public section

/-!
# First lemmas on Artin's braid groups

The defining relations between the Artin generators, the universal property of the presentation
(`CatLib.ArtinBraid.GroupOn.lift`), and induction and extensionality principles.
-/

namespace CatLib.ArtinBraid

namespace GroupOn

variable {n : ℕ}

export _root_.Braid.BraidGroup (σ lift lift_σ hom_ext closure_range_σ)

/-- Evaluation on the standard Artin generators. -/
def mk (n : ℕ) : FreeGroup (Fin (n - 1)) →* GroupOn n :=
  PresentedGroup.mk {r | Relation n r}

/-- The one-letter word `i` represents the generator `σ i`. -/
@[simp]
theorem mk_of (i : Fin (n - 1)) : mk n (FreeGroup.of i) = σ i :=
  rfl

/-- Every braid is represented by a word. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  PresentedGroup.mk_surjective _

/-- To prove a property of all braids it is enough to prove it for the braids of words. -/
theorem induction_on {C : GroupOn n → Prop} (b : GroupOn n)
    (h : ∀ w : FreeGroup (Fin (n - 1)), C (mk n w)) : C b := by
  obtain ⟨w, rfl⟩ := mk_surjective n b
  exact h w

/-- Far commutation: `σ i` and `σ j` commute when `i + 2 ≤ j`. -/
theorem σ_comm {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    σ i * σ j = σ j * σ i := by
  simpa only [adjacent_eq] using (adjacent_far n i.val j.val h).eq

/-- Far commutation, with the larger index first. -/
theorem σ_comm' {i j : Fin (n - 1)} (h : j.val + 2 ≤ i.val) :
    σ i * σ j = σ j * σ i :=
  (σ_comm h).symm

/-- The braid relation between neighbouring generators. -/
theorem σ_braid {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    σ i * σ j * σ i = σ j * σ i * σ j := by
  have e := adjacent_braid n i.val (by omega)
  rw [h, adjacent_eq i, adjacent_eq j] at e
  exact e

/-- The lift of a family, evaluated on the braid of a word, is the value of the word. -/
@[simp]
theorem lift_mk {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (w : FreeGroup (Fin (n - 1))) : lift f hcomm hbraid (mk n w) = FreeGroup.lift f w :=
  rfl

/-- The braid of a word is the value of the word on the Artin generators. -/
theorem mk_eq_lift (n : ℕ) : mk n = FreeGroup.lift (σ : Fin (n - 1) → GroupOn n) :=
  FreeGroup.ext_hom _ _ fun i => (FreeGroup.lift_apply_of (f := σ) (x := i)).symm

/-- A neighbour of a generator is a conjugate of it. -/
theorem σ_eq_conj {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    σ j = σ i * σ j * σ i * (σ i * σ j)⁻¹ := by
  rw [σ_braid h, mul_assoc (σ j), mul_inv_cancel_right]

/-- Any two Artin generators are conjugate. -/
theorem isConj_σ (i j : Fin (n - 1)) : IsConj (σ i) (σ j) := by
  have step : ∀ (a b : Fin (n - 1)), a.val + 1 = b.val → IsConj (σ a) (σ b) := by
    intro a b h
    rw [isConj_iff]
    exact ⟨σ a * σ b, (σ_eq_conj h).symm⟩
  have up : ∀ (d : ℕ) (a b : Fin (n - 1)), a.val + d = b.val → IsConj (σ a) (σ b) := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have : a = b := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro a b h
      have hc : a.val + d < n - 1 := by have := b.isLt; omega
      exact (ih a ⟨a.val + d, hc⟩ rfl).trans (step ⟨a.val + d, hc⟩ b (by simp only; omega))
  rcases le_total i.val j.val with h | h
  · exact up (j.val - i.val) i j (by omega)
  · exact (up (i.val - j.val) j i (by omega)).symm

end GroupOn

end CatLib.ArtinBraid
