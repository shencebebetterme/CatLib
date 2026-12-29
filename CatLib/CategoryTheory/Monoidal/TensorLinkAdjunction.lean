/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:35:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkPowers

/-! # Tensor links from self-adjoint right tensor functors

A natural isomorphism intertwining two self-adjoint functors and respecting
their counits also respects their units. For right tensoring this transports
both evaluation and coevaluation, as required by `TensorLink.Dual`.
-/

@[expose] public section

noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}

/-- A counit-preserving intertwiner between self-adjoint endofunctors
preserves the unit by adjunction. -/
theorem unit_of_counit {L : C ⥤ C} {R : D ⥤ D} (a : L ⊣ L) (b : R ⊣ R)
    (T : F ⋙ R ≅ L ⋙ F)
    (h : ∀ x, R.map (T.hom.app x) ≫ T.hom.app (L.obj x) ≫ F.map (a.counit.app x) =
      b.counit.app (F.obj x)) (x : C) :
    b.unit.app (F.obj x) ≫ R.map (T.hom.app x) ≫ T.hom.app (L.obj x) =
      F.map (a.unit.app x) := by
  rw [← assoc, ← b.homEquiv_apply (F.obj x) (F.obj (L.obj x)) (T.hom.app x)]
  apply (cancel_mono (T.inv.app (L.obj x))).mp
  erw [assoc, Iso.hom_inv_id_app, comp_id]
  apply (b.homEquiv (F.obj x) (F.obj (L.obj x))).symm.injective
  erw [Equiv.symm_apply_apply, b.homEquiv_symm_apply, ← h,
    ← R.map_comp_assoc, assoc, Iso.inv_hom_id_app, comp_id]
  have n := T.hom.naturality (a.unit.app x)
  simp only [Functor.comp_map, Functor.id_obj] at n
  erw [← assoc, n, assoc, ← F.map_comp, a.left_triangle_components, F.map_id, comp_id]

variable [MonoidalCategory C] [MonoidalCategory D] {X : C} {Y : D}

/-- Read an intertwining natural isomorphism as a right tensor link. -/
def ofNatIso (T : F ⋙ tensorRight Y ≅ tensorRight X ⋙ F) : TensorLink F X Y where
  app x := T.app x
  natural f := T.hom.naturality f

variable [ExactPairing X X] [ExactPairing Y Y]

/-- Counit compatibility suffices for both halves of `TensorLink.Dual`. -/
theorem dual_of_counit (T : F ⋙ tensorRight Y ≅ tensorRight X ⋙ F)
    (h : ∀ x, (tensorRight Y).map (T.hom.app x) ≫ T.hom.app ((tensorRight X).obj x) ≫
      F.map ((tensorRightAdjunction X X).counit.app x) =
        (tensorRightAdjunction Y Y).counit.app (F.obj x)) :
    (ofNatIso T).Dual := by
  constructor
  · intro x
    have hu := unit_of_counit (tensorRightAdjunction X X) (tensorRightAdjunction Y Y) T h x
    change ((ρ_ (F.obj x)).inv ≫ F.obj x ◁ η_ Y Y ≫ (α_ _ _ _).inv ≫
      𝟙 (F.obj x ⊗ Y) ▷ Y) ≫ T.hom.app x ▷ Y ≫ T.hom.app (x ⊗ X) =
      F.map ((ρ_ x).inv ≫ x ◁ η_ X X ≫ (α_ _ _ _).inv ≫ 𝟙 (x ⊗ X) ▷ X) at hu
    apply (cancel_epi (ρ_ (F.obj x)).inv).mp
    apply (cancel_mono (F.map (α_ x X X).inv)).mp
    simpa only [unit, mul, ofNatIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      whiskerRightIso_hom, Iso.app_hom, assoc, id_whiskerRight, comp_id, id_comp,
      Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id] using hu
  · intro x
    have hc := h x
    change T.hom.app x ▷ Y ≫ T.hom.app (x ⊗ X) ≫
      F.map (𝟙 (x ⊗ X) ▷ X ≫ (α_ _ _ _).hom ≫ x ◁ ε_ X X ≫ (ρ_ x).hom) =
      𝟙 (F.obj x ⊗ Y) ▷ Y ≫ (α_ _ _ _).hom ≫ F.obj x ◁ ε_ Y Y ≫ (ρ_ _).hom at hc
    erw [id_whiskerRight, id_comp, id_whiskerRight, id_comp] at hc
    apply (cancel_epi (α_ (F.obj x) Y Y).hom).mp
    apply (cancel_mono (F.map (ρ_ x).hom)).mp
    simpa only [unit, mul, ofNatIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      whiskerRightIso_hom, Iso.app_hom, assoc, id_whiskerRight, comp_id, id_comp,
      Iso.hom_inv_id_assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id] using hc.symm

theorem exists_dual_of_counit
    (h : ∃ T : F ⋙ tensorRight Y ≅ tensorRight X ⋙ F,
      ∀ x, (tensorRight Y).map (T.hom.app x) ≫ T.hom.app ((tensorRight X).obj x) ≫
        F.map ((tensorRightAdjunction X X).counit.app x) =
          (tensorRightAdjunction Y Y).counit.app (F.obj x)) :
    ∃ P : TensorLink F X Y, P.Dual := by
  obtain ⟨T, hT⟩ := h
  exact ⟨ofNatIso T, dual_of_counit T hT⟩

end CatLib.TensorLink
