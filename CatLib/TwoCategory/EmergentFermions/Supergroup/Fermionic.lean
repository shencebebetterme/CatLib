/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Point particles of a finite supergroup are fermionic when the supergroup is.
-/
public import CatLib.TwoCategory.EmergentFermions.Supergroup.Unique
public import CatLib.TwoCategory.FusionTwo.TransparentTannakian

@[expose] public section
/-! # Fermionic point particles and fermionic supergroups -/

open CategoryTheory MonoidalCategory Bicategory CatLib.TensorCategory CatLib.TwoCategory
open Functor.LaxMonoidal

universe w' w v' u'

namespace CatLib.HigherCategory.EmergentFermions

variable {k : Type w} [Field k] [CharZero k]

section Braided

variable {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {G : Type w} [Group G] {u : G} {hu : u ∈ Subgroup.center G}
  (hu2 : u ^ 2 = 1) (e : C ≌ FDRep k G) [e.functor.Monoidal]
  (he : ∀ X Y, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
    FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫ μ e.functor Y X)
include hu2 he

/-- A braided linear category that is `Rep(G, u)` is Tannakian exactly when `u = 1`. -/
theorem eq_one_iff_isTannakian [IsAlgClosed k] [Finite G] [e.functor.Linear k] :
    u = 1 ↔ CategoryTheory.IsTannakian k C := by
  constructor
  · rintro rfl
    refine ⟨G, ‹_›, ‹_›, e, { toMonoidal := ‹_›, braided := fun X Y => ?_ }, ‹_›⟩
    rw [he, CatLib.TwoCategory.superBraiding_one]
  · rintro ⟨H, _, _, d, i, hd⟩
    have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
    have : Fact (u ^ 2 = 1) := ⟨hu2⟩
    have : Fact ((1 : H) ∈ Subgroup.center H) := ⟨Subgroup.one_mem _⟩
    have : Fact ((1 : H) ^ 2 = 1) := ⟨one_pow 2⟩
    obtain ⟨φ, hφ⟩ := @exists_mulEquiv_of_equivalence k _ _ G H _ _ u 1 _ _ _ _ _ _ _ C _ _ _ _ _
      e ‹_› ‹_› d i.toMonoidal hd he fun X Y =>
        (Functor.LaxBraided.braided (F := d.functor) X Y).trans
          (congrArg (· ≫ μ d.functor Y X) (CatLib.TwoCategory.superBraiding_one k _ _).symm)
    exact φ.injective (hφ.trans (map_one φ).symm)

end Braided

end CatLib.HigherCategory.EmergentFermions
