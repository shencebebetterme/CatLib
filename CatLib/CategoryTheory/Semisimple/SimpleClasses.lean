/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Simple representatives

Index simple objects by CatLib’s skeleton of the full subcategory of simples.
A complete family with no repetitions gives coordinates on this skeleton.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits

variable {C : Type*} [Category* C]

namespace SimpleClass
section
variable [HasZeroMorphisms C]

theorem eq_of_iso {a b : SimpleClass C} (e : a.rep ≅ b.rep) : a = b := by
  rw [← of_rep a, ← of_rep b]
  exact of_eq_iff.mpr ⟨e⟩

theorem rep_iso (X : C) [Simple X] : Nonempty ((of X).rep ≅ X) :=
  ⟨repOfIso X⟩

theorem eq_of_nonempty_rep_iso {a b : SimpleClass C} (h : Nonempty (a.rep ≅ b.rep)) :
    a = b := eq_of_iso h.some

theorem of_surjective (a : SimpleClass C) : ∃ (X : C) (_ : Simple X), of X = a :=
  ⟨a.rep, inferInstance, a.of_rep⟩

theorem exists_rep (a : SimpleClass C) :
    ∃ (X : C) (h : Simple X), a = @of _ _ _ X h :=
  ⟨a.rep, inferInstance, a.of_rep.symm⟩

theorem exists_iso_rep (X : C) (_hX : Simple X) :
    ∃ a : SimpleClass C, Nonempty (X ≅ a.rep) :=
  ⟨of X, ⟨(repOfIso X).symm⟩⟩

/-- The chosen representatives meet every simple isomorphism class exactly once. -/
theorem existsUnique_in_range (X : C) (_ : Simple X) :
    ∃! Y : C, Y ∈ Set.range (fun i : SimpleClass C => i.rep) ∧ Nonempty (X ≅ Y) := by
  refine ⟨(of X).rep, ⟨⟨_, rfl⟩, ⟨(repOfIso X).symm⟩⟩, ?_⟩
  rintro _ ⟨⟨q, rfl⟩, ⟨e⟩⟩
  exact congrArg rep (eq_of_iso (e.symm ≪≫ (repOfIso X).symm))

/-- The class map of a complete family of pairwise nonisomorphic simples. -/
def equivOfRepresentatives {I : Type*} (s : I → C) (hs : ∀ i, Simple (s i))
    (hinj : ∀ i j, Nonempty (s i ≅ s j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ s i)) : I ≃ SimpleClass C :=
  Equiv.ofBijective (fun i => @of C _ _ (s i) (hs i)) (by
    constructor
    · intro i j hij
      have := hs i
      have := hs j
      exact hinj i j (of_eq_iff.mp hij)
    · intro a
      obtain ⟨i, ⟨e⟩⟩ := hsurj a.rep inferInstance
      have := hs i
      exact ⟨i, (of_eq_iff.mpr ⟨e.symm⟩).trans a.of_rep⟩)

/-- Representatives of a finite simple skeleton form a finite covering family. -/
theorem exists_finset (C : Type*) [Category* C] [HasZeroMorphisms C] [Finite (SimpleClass C)] :
    ∃ s : Finset C, ∀ X : C, Simple X → ∃ Y ∈ s, Nonempty (X ≅ Y) := by
  classical
  have := Fintype.ofFinite (SimpleClass C)
  exact ⟨Finset.univ.image rep, fun X hX =>
    ⟨(of X).rep, Finset.mem_image_of_mem _ (Finset.mem_univ _), ⟨(repOfIso X).symm⟩⟩⟩

/-- A finite covering family can contain repetitions and nonsimple objects. -/
theorem finite_of_finset {s : Finset C}
    (h : ∀ X : C, Simple X → ∃ Y ∈ s, Nonempty (X ≅ Y)) : Finite (SimpleClass C) := by
  have hex : ∀ x : SimpleClass C, ∃ y : s, Nonempty (x.rep ≅ y.1) := fun x =>
    let ⟨y, hy, e⟩ := h x.rep inferInstance
    ⟨⟨y, hy⟩, e⟩
  choose f hf using hex
  exact Finite.of_injective f fun x y hxy =>
    eq_of_iso ((hf x).some ≪≫ eqToIso (congrArg Subtype.val hxy) ≪≫ (hf y).some.symm)

end
end SimpleClass
end CatLib
