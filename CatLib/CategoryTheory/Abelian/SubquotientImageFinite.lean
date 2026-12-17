/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:06:56 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SubquotientImageFiniteness
public import CatLib.CategoryTheory.Abelian.CoverPermutation

/-! # Projective objects in the subquotient image (EGNO 1.8.19 and 6.3.5)

In a target with enough projectives a largest quotient in the image can
be constructed by maximizing length. A map to another object of the image
factors through this quotient by considering its graph together with the
quotient map. Thus the image has its own projective presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [Abelian D]

/-- Every map from X into the full subcategory factors through a single quotient,
provided at least one quotient belongs to the subcategory. -/
theorem exists_universal_quotient (P : ObjectProperty D) [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderFiniteProducts] (finite : ∀ X : D, HasFiniteLength X)
    {X : D} {Y : P.FullSubcategory} (p : X ⟶ Y.obj) [Epi p] :
    ∃ (Q : P.FullSubcategory) (q : X ⟶ Q.obj), Epi q ∧
      ∀ (Z : P.FullSubcategory) (f : X ⟶ Z.obj), ∃ g : Q.obj ⟶ Z.obj, q ≫ g = f := by
  let s (Z : D) := (finite Z).some
  let drop (Z : D) := (s X).length - (s Z).length
  let candidate (n : ℕ) := ∃ (Q : P.FullSubcategory) (q : X ⟶ Q.obj), Epi q ∧ drop Q.obj = n
  have ex : ∃ n, candidate n := ⟨_, Y, p, inferInstance, rfl⟩
  obtain ⟨Q, q, hq, hmin⟩ := Nat.find_spec ex
  refine ⟨Q, q, hq, fun Z f => ?_⟩
  let a := prod.lift q f
  let T : P.FullSubcategory :=
    ⟨Abelian.image a, P.prop_of_mono (Abelian.image.ι a) (P.prop_prod _ _ Q.property Z.property)⟩
  let r : X ⟶ T.obj := Abelian.factorThruImage a
  let b : T.obj ⟶ Q.obj := Abelian.image.ι a ≫ prod.fst
  have hr : Epi r := inferInstanceAs (Epi (Abelian.factorThruImage a))
  have eq : r ≫ b = q := by simp [r, b, a]
  have hb : Epi b := epi_of_epi_fac eq
  have le := Nat.find_min' ex (show candidate (drop T.obj) from ⟨T, r, hr, rfl⟩)
  have hu := (ObjectCompositionSeries.length_epi r (s X) (s T.obj)).1
  obtain ⟨hl, hi⟩ := ObjectCompositionSeries.length_epi b (s T.obj) (s Q.obj)
  have : IsIso b := hi (by unfold drop at hmin le; omega)
  refine ⟨inv b ≫ Abelian.image.ι a ≫ prod.snd, ?_⟩
  rw [← eq, Category.assoc, IsIso.hom_inv_id_assoc]
  simp [r, a]

/-- A projective in the ambient category presents an object in the subcategory
via its universal quotient. -/
theorem enoughProjectives_of_closedUnderSubobjects (P : ObjectProperty D)
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderFiniteProducts]
    [P.ι.PreservesEpimorphisms] [EnoughProjectives D] (finite : ∀ X : D, HasFiniteLength X) :
    EnoughProjectives P.FullSubcategory := by
  constructor
  intro Y
  obtain ⟨A⟩ := EnoughProjectives.presentation Y.obj
  obtain ⟨Q, q, hq, lift⟩ := exists_universal_quotient P finite (Y := Y) A.f
  have hQ : Projective Q := by
    constructor
    intro Z T g e he
    obtain ⟨a, ha⟩ := Projective.factors (q ≫ P.ι.map g) (P.ι.map e)
    obtain ⟨b, hb⟩ := lift Z a
    refine ⟨P.homMk b, P.ι.map_injective ((cancel_epi q).mp ?_)⟩
    rw [Functor.map_comp, ← Category.assoc]
    exact (congrArg (fun t => t ≫ P.ι.map e) hb).trans ha
  obtain ⟨f, hf⟩ := lift Y A.f
  have : Epi f := epi_of_epi_fac hf
  exact ⟨{ p := Q, projective := hQ, f := P.homMk f
           epi := P.ι.epi_of_epi_map (f := P.homMk f) this }⟩

namespace subquotientImage

/-- The image is finite for a finite abelian target. In particular this applies
to the image of every tensor functor of finite tensor categories in §6.3. -/
theorem finiteAbelian (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [Linear k D] [FiniteAbelianCategory k C] [FiniteAbelianCategory k D]
    (F : C ⥤ D) [F.Additive] [F.PreservesEpimorphisms] :
    FiniteAbelianCategory k (subquotientImage F).FullSubcategory :=
  (finiteAbelian_iff_enoughProjectives k F).mpr
    (enoughProjectives_of_closedUnderSubobjects _ (LocallyFinite.finite_length (k := k)))

end subquotientImage
end CatLib
