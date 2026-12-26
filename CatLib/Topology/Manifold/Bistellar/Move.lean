/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Image
public import Mathlib.Logic.Relation

@[expose] public section
/-! # Bistellar moves on the tetrahedra of a singular 3-manifold -/

namespace CatLib.FusionCategory.Bistellar

universe u

variable {V : Type u} [DecidableEq V]

/-- The tetrahedra on `A ∪ B` omitting a vertex of `B`. -/
def omitting (A B : Finset V) : Finset (Finset V) := B.image (A ∪ B).erase

theorem mem_omitting {A B f : Finset V} :
    f ∈ omitting A B ↔ ∃ b ∈ B, (A ∪ B).erase b = f := by
  simp [omitting]

/-- The tetrahedra after the bistellar move at `A` and `B`. -/
def flip (F : Finset (Finset V)) (A B : Finset V) : Finset (Finset V) :=
  (F \ omitting A B) ∪ omitting B A

variable {F : Finset (Finset V)} {A B : Finset V}

theorem mem_flip {f : Finset V} : f ∈ flip F A B ↔
    (f ∈ F ∧ f ∉ omitting A B) ∨ f ∈ omitting B A := by
  simp [flip]

theorem erase_injOn (s : Finset V) : Set.InjOn s.erase s := fun a ha b hb h => by
  by_contra hne
  exact Finset.notMem_erase a s (h ▸ Finset.mem_erase.2 ⟨hne, ha⟩)

theorem card_erase_inter_erase {s : Finset V} {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    (s.erase a ∩ s.erase b).card + 2 = s.card := by
  have h : s.erase a ∩ s.erase b = (s.erase a).erase b := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hne.symm, hb⟩
  have h₁ := Finset.card_erase_add_one hb'
  have h₂ := Finset.card_erase_add_one ha
  rw [h]; omega

/-- The tetrahedra on the five vertices that omit a vertex of `B` and contain `t`. -/
theorem card_filter_omitting (A B t : Finset V) (ht : t ⊆ A ∪ B) :
    ((omitting A B).filter fun g => t ⊆ g).card = (B \ t).card := by
  have h : (omitting A B).filter (fun g => t ⊆ g) = (B \ t).image (A ∪ B).erase := by
    ext g
    simp only [Finset.mem_filter, mem_omitting, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hg⟩
      exact ⟨b, ⟨hb, fun hbt => (Finset.mem_erase.1 (hg hbt)).1 rfl⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hbt⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, Finset.subset_erase.2 ⟨ht, hbt⟩⟩
  rw [h, Finset.card_image_of_injOn]
  exact (erase_injOn _).mono fun x hx =>
    Finset.mem_union_right A (Finset.mem_sdiff.1 hx).1

theorem subset_union_of_subset_omitting {A B f t : Finset V} (hf : f ∈ omitting A B)
    (ht : t ⊆ f) : t ⊆ A ∪ B := by
  obtain ⟨b, -, rfl⟩ := mem_omitting.1 hf
  exact ht.trans (Finset.erase_subset _ _)

end CatLib.FusionCategory.Bistellar
