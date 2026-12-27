/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The identification of the free local modules with the free modules is monoidal.
-/
public import CatLib.TensorCategory.LocalBridge.Free

@[expose] public section
/-!
# The free local modules are the free modules, monoidally

Let `A` be a separable commutative algebra of a braided monoidal category `C` with
coequalizers preserved by the tensor product, and let the functor
`CatLib.LocalModules.toProjMod hA` from the local `A`-modules to the retracts of free
`A`-modules carry a monoidal structure whose tensorators and unit morphism correspond, under
`CatLib.LocalModules.ev`, to the projections `M ⊗ N ⟶ M ⊗_A N` and to the unit of `A`.  Then
the natural isomorphism `CatLib.LocalModules.freeOnToProjModIso G h hA` between the free
local module functor along a monoidal functor `G`, followed by `toProjMod hA`, and the free
module functor on the values of `G` is monoidal
(`CatLib.LocalModules.isMonoidal_freeOnToProjModIso_hom`).
-/

universe v v₁ u u₁

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CatLib.LocalModules
open CatLib.TensorCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- The morphism of free modules from the free module on `X` to the free module on a module
`M` given by a morphism `g : X ⟶ M` of `C` followed by the section of the action. -/
noncomputable def ofFreeHom (hA : IsSeparableAlgebraObject A) (M : LocalModules A) {X : C}
    (g : X ⟶ M.obj.A) : (FreeMod.of X : FreeMod A) ⟶ FreeMod.of M.obj.A :=
  ⟨g ≫ sec hA M⟩

/-- The morphism of `C` of `ofFreeHom hA M g` is `g` followed by the section of the action. -/
@[simp] theorem ofFreeHom_hom (hA : IsSeparableAlgebraObject A) (M : LocalModules A) {X : C}
    (g : X ⟶ M.obj.A) : (ofFreeHom hA M g).hom = g ≫ sec hA M := rfl

variable [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Moving a factor `A` to the right past a local module `N` and letting it act on `M ⊗_A N`
is letting it act on `M`. -/
theorem slide_tensorπ_act (M N : LocalModules A) :
    FreeMod.slide A M.obj.A N.obj.A ≫ tensorπ M N ▷ A ≫ (M ⊗ N).obj.a = M.obj.a ▷ N.obj.A ≫ tensorπ M N := by
  rw [tensorπ_act, tensorπ_condition, lact_eq_inv, FreeMod.slide]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- A composite of morphisms of free modules with values in the free module on `M ⊗ N`,
followed by the projection to `M ⊗_A N` and the action. -/
theorem comp_hom_tensorπ_act (M N : LocalModules A) {V W : FreeMod A} (ψ : V ⟶ W)
    (φ : W ⟶ FreeMod.of (M.obj.A ⊗ N.obj.A)) :
    (ψ ≫ φ).hom ≫ tensorπ M N ▷ A ≫ (M ⊗ N).obj.a =
      ψ.hom ≫ (φ.hom ≫ tensorπ M N ▷ A ≫ (M ⊗ N).obj.a) ▷ A ≫ (M ⊗ N).obj.a := by
  have h := comp_hom_act (M ⊗ N) ψ (φ ≫ (FreeMod.inc (tensorπ M N) :
    (FreeMod.of (M.obj.A ⊗ N.obj.A) : FreeMod A) ⟶ FreeMod.of (M ⊗ N).obj.A))
  rw [← Category.assoc ψ,
    FreeMod.comp_inc_hom (W := FreeMod.of (M.obj.A ⊗ N.obj.A)) (U := FreeMod.of (M ⊗ N).obj.A) (ψ ≫ φ)
      (tensorπ M N),
    FreeMod.comp_inc_hom (W := FreeMod.of (M.obj.A ⊗ N.obj.A)) (U := FreeMod.of (M ⊗ N).obj.A) φ
      (tensorπ M N)] at h
  simpa only [Category.assoc] using h

/-- The tensor product of the morphisms of free modules given by `g : X ⟶ M` and
`g' : Y ⟶ N`, followed by the projection to `M ⊗_A N` and the action, is `g ⊗ g'` followed by
the projection. -/
theorem tensorHom_ofFreeHom_hom_tensorπ_act (hA : IsSeparableAlgebraObject A) (M N : LocalModules A)
    {X Y : C} (g : X ⟶ M.obj.A) (g' : Y ⟶ N.obj.A) :
    (ofFreeHom hA M g ⊗ₘ ofFreeHom hA N g').hom ≫ tensorπ M N ▷ A ≫ (M ⊗ N).obj.a =
      (g ⊗ₘ g') ≫ tensorπ M N := by
  have h1 : ((FreeMod.of M.obj.A : FreeMod A) ◁ ofFreeHom hA N g').hom ≫
      tensorπ M N ▷ A ≫ (M ⊗ N).obj.a = M.obj.A ◁ g' ≫ tensorπ M N := by
    rw [FreeMod.whiskerLeft_hom, ofFreeHom_hom, Category.assoc, tensorπ_act,
      Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Category.assoc, sec_act,
      Category.comp_id]
  have h2 : FreeMod.slide A M.obj.A Y ≫ (M.obj.A ◁ g' ≫ tensorπ M N) ▷ A ≫ (M ⊗ N).obj.a =
      (M.obj.A ⊗ A) ◁ g' ≫ M.obj.a ▷ N.obj.A ≫ tensorπ M N := by
    rw [comp_whiskerRight, Category.assoc, ← FreeMod.whiskerLeft_slide_assoc, slide_tensorπ_act]
  rw [FreeMod.tensorHom_eq, comp_hom_tensorπ_act, h1, FreeMod.whiskerRight_hom, ofFreeHom_hom]
  dsimp only
  rw [Category.assoc, h2, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    sec_act, Category.comp_id, MonoidalCategory.tensorHom_def, Category.assoc]

section Monoidal

variable (hA : IsSeparableAlgebraObject A) [(toProjMod hA).Monoidal]

/-- The tensor product of the morphisms from free modules given by `g : X ⟶ M` and
`g' : Y ⟶ N`, followed by the tensorator of `toProjMod hA`, corresponds to `g ⊗ g'` followed by
the projection to `M ⊗_A N`. -/
theorem ev_tensorHom_ofFree_comp_μ
    (hμ : ∀ M N : LocalModules A, ev hA (μ (toProjMod hA) M N) = tensorπ M N) (M N : LocalModules A)
    {X Y : C} (g : X ⟶ M.obj.A) (g' : Y ⟶ N.obj.A) :
    ev hA ((ofFree hA M g ⊗ₘ ofFree hA N g') ≫ μ (toProjMod hA) M N) =
      (g ⊗ₘ g') ≫ tensorπ M N := by
  rw [ev_comp, hμ]
  exact tensorHom_ofFreeHom_hom_tensorπ_act hA M N g g'

end Monoidal

section Functor

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (G : D ⥤ C) [G.Monoidal]
  (h : ∀ d, Centralizes (G.obj d) A)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The tensorator of the free module functor on the values of `G` is that of `G`. -/
theorem μ_comp_free_f (X Y : D) :
    (μ (G ⋙ ProjMod.free A) X Y).f =
      (FreeMod.inc (μ G X Y) :
        (FreeMod.of (G.obj X ⊗ G.obj Y) : FreeMod A) ⟶ FreeMod.of (G.obj (X ⊗ Y))) := by
  change (𝟙 (FreeMod.of (G.obj X ⊗ G.obj Y) : FreeMod A) ≫ 𝟙 _) ≫ FreeMod.inc (μ G X Y) = _
  rw [Category.id_comp, Category.id_comp]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The unit morphism of the free module functor on the values of `G` is that of `G`. -/
theorem ε_comp_free_f :
    (ε (G ⋙ ProjMod.free A)).f =
      (FreeMod.inc (ε G) : (FreeMod.of (𝟙_ C) : FreeMod A) ⟶ FreeMod.of (G.obj (𝟙_ D))) := by
  change (𝟙 (FreeMod.of (𝟙_ C) : FreeMod A) ≫ 𝟙 _) ≫ FreeMod.inc (ε G) = _
  rw [Category.id_comp, Category.id_comp]

variable (hA : IsSeparableAlgebraObject A) [(toProjMod hA).Monoidal]

/-- **The free local modules are the free modules, monoidally.**  If the tensorators and the
unit morphism of a monoidal structure on `toProjMod hA` correspond to the projections
`M ⊗ N ⟶ M ⊗_A N` and to the unit of `A`, the natural isomorphism between the free local
module functor along a monoidal functor `G` followed by `toProjMod hA` and the free module
functor on the values of `G` is monoidal. -/
theorem isMonoidal_freeOnToProjModIso_hom
    (hμ : ∀ M N : LocalModules A, ev hA (μ (toProjMod hA) M N) = tensorπ M N)
    (hε : ev hA (ε (toProjMod hA)) = unitGen A) :
    NatTrans.IsMonoidal (freeOnToProjModIso G h hA).hom := by
  -- the two laws for the inverse isomorphism
  have hunit : ε (freeOn G A h ⋙ toProjMod hA) =
      ε (G ⋙ ProjMod.free A) ≫ (freeOnToProjModIso G h hA).inv.app (𝟙_ D) := by
    apply toProjMod_hom_ext hA
    have hL : ev hA (ε (freeOn G A h ⋙ toProjMod hA)) =
        unitGen A ≫ (ε (freeOn G A h)).hom.f := by
      rw [Functor.LaxMonoidal.comp_ε, ev_comp_map, hε]
    have hR : ev hA (ε (G ⋙ ProjMod.free A) ≫
        (freeOnToProjModIso G h hA).inv.app (𝟙_ D)) =
        ε G ≫ freeOnGen G h (𝟙_ D) := by
      rw [ev_comp, ε_comp_free_f, FreeMod.inc_hom, freeOnToProjModIso_inv_app, ev_ofFree]
      exact (Category.assoc _ _ _).trans
        (congrArg (ε G ≫ ·) (unit_whiskerRight_act _ (freeOnGen G h (𝟙_ D))))
    rw [hL, hR]
    have e := (NatTrans.IsMonoidal.unit (τ := freeUnit G h)).symm
    rw [Functor.LaxMonoidal.comp_ε, forget_ε] at e
    exact e
  have htensor : ∀ X Y : D,
      ((freeOnToProjModIso G h hA).inv.app X ⊗ₘ
          (freeOnToProjModIso G h hA).inv.app Y) ≫
        μ (freeOn G A h ⋙ toProjMod hA) X Y =
      μ (G ⋙ ProjMod.free A) X Y ≫ (freeOnToProjModIso G h hA).inv.app (X ⊗ Y) := by
    intro X Y
    apply toProjMod_hom_ext hA
    have hL : ev hA (((freeOnToProjModIso G h hA).inv.app X ⊗ₘ
          (freeOnToProjModIso G h hA).inv.app Y) ≫
        μ (freeOn G A h ⋙ toProjMod hA) X Y) =
        ((freeOnGen G h X ⊗ₘ freeOnGen G h Y) ≫
          tensorπ ((freeOn G A h).obj X) ((freeOn G A h).obj Y)) ≫
            (μ (freeOn G A h) X Y).hom.f := by
      rw [Functor.LaxMonoidal.comp_μ, ← Category.assoc, ev_comp_map]
      exact congrArg (· ≫ (μ (freeOn G A h) X Y).hom.f)
        (ev_tensorHom_ofFree_comp_μ hA hμ _ _ _ _)
    have hR : ev hA (μ (G ⋙ ProjMod.free A) X Y ≫
        (freeOnToProjModIso G h hA).inv.app (X ⊗ Y)) =
        μ G X Y ≫ freeOnGen G h (X ⊗ Y) := by
      rw [ev_comp, μ_comp_free_f, FreeMod.inc_hom, freeOnToProjModIso_inv_app, ev_ofFree]
      exact (Category.assoc _ _ _).trans
        (congrArg (μ G X Y ≫ ·) (unit_whiskerRight_act _ (freeOnGen G h (X ⊗ Y))))
    rw [hL, hR]
    have e := (NatTrans.IsMonoidal.tensor (τ := freeUnit G h) X Y).symm
    rw [Functor.LaxMonoidal.comp_μ, forget_tensorator] at e
    exact (Category.assoc _ _ _).trans e
  refine ⟨?_, fun X Y => ?_⟩
  · rw [hunit, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  · have h1 : ((freeOnToProjModIso G h hA).hom.app X ⊗ₘ
          (freeOnToProjModIso G h hA).hom.app Y) ≫
        ((freeOnToProjModIso G h hA).inv.app X ⊗ₘ
          (freeOnToProjModIso G h hA).inv.app Y) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app, id_tensorHom_id]
    calc μ (freeOn G A h ⋙ toProjMod hA) X Y ≫
          (freeOnToProjModIso G h hA).hom.app (X ⊗ Y)
        = (((freeOnToProjModIso G h hA).hom.app X ⊗ₘ
              (freeOnToProjModIso G h hA).hom.app Y) ≫
            ((freeOnToProjModIso G h hA).inv.app X ⊗ₘ
              (freeOnToProjModIso G h hA).inv.app Y)) ≫
            μ (freeOn G A h ⋙ toProjMod hA) X Y ≫
              (freeOnToProjModIso G h hA).hom.app (X ⊗ Y) := by
          rw [h1, Category.id_comp]
      _ = ((freeOnToProjModIso G h hA).hom.app X ⊗ₘ
            (freeOnToProjModIso G h hA).hom.app Y) ≫ μ (G ⋙ ProjMod.free A) X Y := by
          rw [Category.assoc, reassoc_of% htensor X Y, Iso.inv_hom_id_app]
          exact congrArg (_ ≫ ·) (Category.comp_id _)

end Functor

end CatLib.LocalModules
