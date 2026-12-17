/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:42:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SuperLines
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # From a complete family of line summands to a super decomposition -/

@[expose] public section
noncomputable section
namespace CatLib.OrthogonalLines
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
  [Preadditive C] [Preadditive E] {X L : C} {n : ℕ} (P : OrthogonalLines X n)

theorem map_total (F : C ⥤ E) [F.Monoidal] [F.Additive] (h : P.total = 𝟙 X) :
    (P.map F).total = 𝟙 _ := by
  have e := congrArg F.map h
  rw [total,F.map_sum,F.map_id] at e
  unfold total
  refine (Finset.sum_congr rfl fun j _ => ?_).trans e
  exact (F.map_comp (P.p j) (P.i j)).symm

variable [HasFiniteBiproducts C]

/-- The complete matrix of projections and inclusions is an isomorphism. -/
def decomposition (h : P.total = 𝟙 X) : X ≅ ⨁ P.line where
  hom := biproduct.lift P.p
  inv := biproduct.desc P.i
  hom_inv_id := by rw [biproduct.lift_desc]; exact h
  inv_hom_id := by
    apply biproduct.hom_ext
    intro j
    apply biproduct.hom_ext'
    intro i
    rw [Category.assoc,biproduct.lift_π,biproduct.ι_desc_assoc,
      Category.id_comp,biproduct.ι_π]
    by_cases e : i = j
    · subst i
      simpa using P.retract j
    · simpa [e] using P.orth i j e

/-- The complete family is a direct sum of even and odd lines. -/
theorem super_decomposition (h : P.IsSuper L) (e : P.total = 𝟙 X) :
    ∃ parity : Fin n → Bool, Nonempty (X ≅ ⨁ fun j => if parity j then L else 𝟙_ C) := by
  have choice (j : Fin n) :
      ∃ b : Bool, Nonempty (P.line j ≅ if b then L else 𝟙_ C) := by
    rcases h j with q | q
    · exact ⟨false,q⟩
    · exact ⟨true,q⟩
  choose parity hp using choice
  exact ⟨parity,⟨P.decomposition e ≪≫ biproduct.mapIso (fun j => (hp j).some)⟩⟩

end CatLib.OrthogonalLines
