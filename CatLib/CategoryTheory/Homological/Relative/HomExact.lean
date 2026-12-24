/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:43:01 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.AllowableExact

/-! # The Hom criterion for relative projectivity

FGS Lemma 2.5, including exactness at all three Hom groups.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {P Q V : C} {p : P ⟶ V} {q : Q ⟶ V}

/-- The Hom test over a faithful functor. -/
theorem IsProjectiveRelativeTo.iff_hom_exact [U.Faithful] :
    IsProjectiveRelativeTo U P ↔
      ∀ (X Y Z : C) (i : X ⟶ Y) (q : Y ⟶ Z), AllowableExact U i q →
        Function.Injective (fun f : P ⟶ X => f ≫ i) ∧
        Function.Exact (fun f : P ⟶ X => f ≫ i) (fun f : P ⟶ Y => f ≫ q) ∧
        Function.Surjective (fun f : P ⟶ Y => f ≫ q) := by
  constructor
  · intro hp X Y Z i q h
    let := h.mono
    let := h.split
    refine ⟨fun _ _ e => (cancel_mono i).mp e, ?_, fun f => hp q f⟩
    intro f
    exact ⟨fun e => ⟨h.lift f e, h.lift_i _ _⟩, by
      rintro ⟨g, rfl⟩
      exact (assoc _ _ _).trans (by rw [h.zero, comp_zero])⟩
  · intro h Y Z q hq f
    have : Epi q := U.epi_of_epi_map inferInstance
    exact (h (kernel q) Y Z (kernel.ι q) q
      ⟨kernel.condition q, { exact := ShortComplex.exact_kernel q }, hq⟩).2.2 f

end CatLib
