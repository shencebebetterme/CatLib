/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:41:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraQuotient

/-! # Existence of a simple quotient algebra

The maximal two-sided ideal step of Ostrik–Utiralova, Theorem 5.13.
Choose a nonzero algebra quotient of least composition length. Another
proper nonzero quotient of its regular bimodule would give a smaller
algebra quotient by descent of multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Limits
open scoped MonObj Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] [RigidCategory C]

/-- The underlying-object functor on internal bimodules, presented as
left actions on right modules. -/
abbrev carrier (A : Mon C) :=
  (leftActionMonad (RightModules A.X) A.X).forget ⋙ (rightModuleMonad A.X).forget

/-- Simplicity as a bimodule can be tested by algebra quotients. -/
theorem simple_regular_of_quotients (A : Mon C) (nz : ¬ IsZero A.X)
    (minimal : ∀ (B : Mon C) (f : A ⟶ B) [Epi f.hom], ¬ IsZero B.X → IsIso f.hom) :
    Simple ((toActionModules A A).obj (Bimod.regular A)) := by
  apply simple_of_cosimple
  intro Z q eq
  let U := carrier A
  have nz' : ¬ IsZero (U.obj ((toActionModules A A).obj (Bimod.regular A))) := nz
  constructor
  · intro h hq
    have z : U.map q = 0 := by rw [hq, Functor.map_zero]
    apply nz'
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← cancel_mono (U.map q), Category.id_comp, zero_comp]
    exact z
  · intro h
    have n : ¬ IsZero (U.obj Z) := fun z =>
      h (U.map_injective (by rw [Functor.map_zero]; exact z.eq_of_tgt _ _))
    let P := (fromActionModules A A).obj Z
    let p : Bimod.regular A ⟶ P := (fromActionModules A A).map q
    have : Epi p.hom := U.map_epi q
    let := AlgebraQuotient.monObj p
    let f : A ⟶ Mon.mk P.X := { hom := p.hom, isMonHom_hom := AlgebraQuotient.isMonHom p }
    have : Epi f.hom := inferInstanceAs (Epi p.hom)
    have : IsIso (U.map q) := minimal _ f n
    exact isIso_of_reflects_iso q U

/-- Every nonzero algebra has an algebra quotient simple as a bimodule. -/
theorem exists_simple_quotient (length : ∀ X : C, HasFiniteLength X)
    (A : Mon C) (nz : ¬ IsZero A.X) :
    ∃ (B : Mon C) (f : A ⟶ B), Epi f.hom ∧ ¬ IsZero B.X ∧
      Simple ((toActionModules B B).obj (Bimod.regular B)) := by
  let s (X : C) := Classical.choice (length X)
  let good (n : ℕ) := ∃ (B : Mon C) (f : A ⟶ B), Epi f.hom ∧ ¬ IsZero B.X ∧ (s B.X).length = n
  have ex : ∃ n, good n := ⟨_, A, 𝟙 A, inferInstanceAs (Epi (𝟙 A.X)), nz, rfl⟩
  obtain ⟨B, f, hf, nb, len⟩ := Nat.find_spec ex
  refine ⟨B, f, hf, nb, simple_regular_of_quotients B nb ?_⟩
  intro D g hg nd
  obtain ⟨le, iso⟩ := ObjectCompositionSeries.length_epi g.hom (s B.X) (s D.X)
  refine iso (le_antisymm le (len.trans_le (Nat.find_min' ex ?_)))
  exact ⟨D, f ≫ g, inferInstanceAs (Epi (f.hom ≫ g.hom)), nd, rfl⟩

end CatLib.Bimodule
