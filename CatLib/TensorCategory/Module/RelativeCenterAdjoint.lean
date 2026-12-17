/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:06:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.TensorAdjointProjection
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-! # Lifting an adjoint to the relative center

Let `G ⊣ F`, with `F : C → D` strong monoidal and `C` rigid. An object
`P ∈ Z_F(D)` gives a half-braiding on `G(P)` by conjugating `G(c_{P,X})`
with the two projection formulas. The adjunction unit intertwines the
crossings and detects morphisms out of `G(P) ⊗ X`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory TensorFunctor RelativeHalfBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (a : G ⊣ F)

/-- Tensoring the adjunction unit with `F(X)` represents maps
`G(P) ⊗ X → Y` by maps `P ⊗ F(X) → F(Y)`. -/
def tensorHomEquiv [RightRigidCategory C] (P : D) (X Y : C) :
    (G.obj P ⊗ X ⟶ Y) ≃ (P ⊗ F.obj X ⟶ F.obj Y) :=
  ((rightProjection a P X).symm.homCongr (Iso.refl _)).trans (a.homEquiv _ _)

theorem tensorHomEquiv_apply [RightRigidCategory C] {P : D} {X Y : C} (f : G.obj P ⊗ X ⟶ Y) :
    tensorHomEquiv a P X Y f = a.unit.app P ▷ F.obj X ≫ μ F (G.obj P) X ≫ F.map f := by
  change a.unit.app _ ≫ F.map ((rightProjection a P X).hom ≫ f ≫ 𝟙 _) = _
  rw [Category.comp_id, F.map_comp, unit_rightProjection_assoc]

variable [RigidCategory C] (P : RelativeCenter F)

/-- The half-braiding on the left adjoint moves `G(P) ⊗ X` across via
`G(P ⊗ F(X)) ≅ G(F(X) ⊗ P)`. -/
def adjointCrossing (X : C) : G.obj P.1 ⊗ X ≅ X ⊗ G.obj P.1 :=
  (rightProjection a P.1 X).symm ≪≫ G.mapIso (P.2.β X) ≪≫ leftProjection a X P.1

@[reassoc] theorem unit_adjointCrossing (X : C) :
    a.unit.app P.1 ▷ F.obj X ≫ (mapCrossing F (adjointCrossing a P X)).hom =
      (P.2.β X).hom ≫ F.obj X ◁ a.unit.app P.1 := by
  simp only [mapCrossing_hom, adjointCrossing, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    F.map_comp, Category.assoc]
  rw [← Category.assoc (a.unit.app P.1 ▷ _), ← unit_rightProjection a,
    Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
    ← Category.assoc (a.unit.app _)]
  have hn := a.unit.naturality (P.2.β X).hom
  change (P.2.β X).hom ≫ a.unit.app _ = a.unit.app _ ≫ F.map (G.map (P.2.β X).hom) at hn
  rw [← hn, Category.assoc, unit_leftProjection_assoc, μ_δ, Category.comp_id]

/-- A pair of crossings with `X` are equal as soon as they give the same
map on `P ⊗ F(X)` after transposing along the adjunction. -/
theorem crossing_ext {X Y : C} {f g : G.obj P.1 ⊗ X ≅ Y ⊗ G.obj P.1}
    (h : a.unit.app P.1 ▷ F.obj X ≫ (μ F _ X ≫ F.map f.hom ≫ δ F Y _) =
      a.unit.app P.1 ▷ F.obj X ≫ (μ F _ X ≫ F.map g.hom ≫ δ F Y _)) : f = g := by
  apply Iso.ext
  apply (tensorHomEquiv a P.1 X _).injective
  rw [tensorHomEquiv_apply, tensorHomEquiv_apply]
  apply (cancel_mono (δ F Y (G.obj P.1))).mp
  simpa only [Category.assoc] using h

@[reassoc] theorem crossTests_comm {E : Type*} [Category* E] [MonoidalCategory E]
    {U V X Y : E} (t : U ⟶ V) {bx : U ⊗ X ≅ X ⊗ U} {by' : U ⊗ Y ≅ Y ⊗ U}
    {cx : V ⊗ X ≅ X ⊗ V} {cy : V ⊗ Y ≅ Y ⊗ V}
    (hx : t ▷ X ≫ cx.hom = bx.hom ≫ X ◁ t) (hy : t ▷ Y ≫ cy.hom = by'.hom ≫ Y ◁ t) :
    t ▷ (X ⊗ Y) ≫ (crossTests cx cy).hom = (crossTests bx by').hom ≫ (X ⊗ Y) ◁ t := by
  change t ▷ (X ⊗ Y) ≫ ((α_ V X Y).inv ≫ cx.hom ▷ Y ≫ (α_ X V Y).hom ≫ X ◁ cy.hom ≫
    (α_ X Y V).inv) = ((α_ U X Y).inv ≫ bx.hom ▷ Y ≫ (α_ X U Y).hom ≫ X ◁ by'.hom ≫
    (α_ X Y U).inv) ≫ (X ⊗ Y) ◁ t
  simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hx, comp_whiskerRight,
    Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hy,
    whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]

theorem adjointCrossing_monoidal (X Y : C) :
    adjointCrossing a P (X ⊗ Y) = crossTests (adjointCrossing a P X) (adjointCrossing a P Y) := by
  apply crossing_ext a P
  change _ ▷ _ ≫ (mapCrossing F _).hom = _ ▷ _ ≫ (mapCrossing F _).hom
  rw [unit_adjointCrossing]
  apply (cancel_epi (P.1 ◁ μ F X Y)).mp
  have w : P.1 ◁ μ F X Y ≫ (P.2.β (X ⊗ Y)).hom =
      (crossTests (P.2.β X) (P.2.β Y)).hom ≫ μ F X Y ▷ P.1 := by
    simpa [crossTests] using P.2.monoidal X Y
  erw [← Category.assoc, w, Category.assoc, ← whisker_exchange (μ F X Y) (a.unit.app P.1),
    whisker_exchange_assoc (a.unit.app P.1) (μ F X Y)]
  simp only [Functor.comp_obj, Functor.id_obj]
  rw [mapCrossTests F (adjointCrossing a P X) (adjointCrossing a P Y)]
  simpa only [Functor.id_obj, Functor.comp_obj, Category.assoc] using
    (crossTests_comm_assoc _ (unit_adjointCrossing a P X) (unit_adjointCrossing a P Y)
      (μ F X Y ▷ F.obj (G.obj P.1))).symm

theorem adjointCrossing_naturality {X Y : C} (f : X ⟶ Y) :
    G.obj P.1 ◁ f ≫ (adjointCrossing a P Y).hom =
      (adjointCrossing a P X).hom ≫ f ▷ G.obj P.1 := by
  apply (tensorHomEquiv a P.1 X _).injective
  rw [tensorHomEquiv_apply, tensorHomEquiv_apply]
  apply (cancel_mono (δ F Y (G.obj P.1))).mp
  simp only [F.map_comp, Category.assoc, ← μ_natural_right_assoc, ← δ_natural_left]
  erw [← whisker_exchange_assoc (a.unit.app P.1) (F.map f)]
  rw [show μ F _ Y ≫ F.map (adjointCrossing a P Y).hom ≫ δ F Y _ = _ from
    (mapCrossing_hom F (adjointCrossing a P Y)).symm, unit_adjointCrossing]
  erw [← Category.assoc, P.2.naturality f, Category.assoc, ← whisker_exchange (F.map f) (a.unit.app P.1)]
  simpa only [Functor.id_obj, Functor.comp_obj, mapCrossing_hom, Category.assoc] using
    (unit_adjointCrossing_assoc a P X (F.map f ▷ F.obj (G.obj P.1))).symm

/-- The object `G(P)` in the ordinary center, characterized by the central
unit map `P → F(G(P))` in the relative center. -/
def adjointObj : Center C := ⟨G.obj P.1, {
  β := adjointCrossing a P
  monoidal X Y := congrArg Iso.hom (adjointCrossing_monoidal a P X Y)
  naturality f := adjointCrossing_naturality a P f }⟩

theorem transpose_comm_iff (Z : Center C) (h : G.obj P.1 ⟶ Z.1) (X : C) :
    h ▷ X ≫ (Z.2.β X).hom = (adjointCrossing a P X).hom ≫ X ◁ h ↔
    ((a.homEquiv _ _) h) ▷ F.obj X ≫ (mapCrossing F (Z.2.β X)).hom =
      (P.2.β X).hom ≫ F.obj X ◁ ((a.homEquiv _ _) h) := by
  rw [← (tensorHomEquiv a P.1 X _).injective.eq_iff, ← cancel_mono (δ F X Z.1)]
  simp only [tensorHomEquiv_apply, Adjunction.homEquiv_unit, F.map_comp, Category.assoc,
    ← μ_natural_left_assoc, ← δ_natural_right, comp_whiskerRight, whiskerLeft_comp]
  have w := unit_adjointCrossing_assoc a P X (F.obj X ◁ F.map h)
  simp only [mapCrossing_hom, Category.assoc] at w ⊢
  rw [w]

/-- The adjunction bijection restricts to
`Hom_{Z(C)}(G(P),Z) ≃ Hom_{Z_F(D)}(P,F(Z))`. -/
def adjointHomEquiv (Z : Center C) : (adjointObj a P ⟶ Z) ≃ (P ⟶ (push F).obj Z) where
  toFun h := ⟨a.homEquiv _ _ h.f, fun X => (transpose_comm_iff a P Z h.f X).mp (h.comm X)⟩
  invFun f := ⟨(a.homEquiv _ _).symm f.f, fun X => (transpose_comm_iff a P Z _ X).mpr (by
    rw [Equiv.apply_symm_apply]; exact f.comm X)⟩
  left_inv h := Center.ext _ _ ((a.homEquiv _ _).symm_apply_apply h.f)
  right_inv f := Hom.ext ((a.homEquiv _ _).apply_symm_apply f.f)

/-- The tensor functor on centers has a left adjoint whose underlying object
at `P` is `G(P)`. Its counit and unit transpose by the original adjunction. -/
def liftAdjunction : Σ H : RelativeCenter F ⥤ Center C, H ⊣ push F := by
  let e := adjointHomEquiv a
  have natural (P : RelativeCenter F) (Z W : Center C) (g : Z ⟶ W) (f : adjointObj a P ⟶ Z) :
      e P W (f ≫ g) = e P Z f ≫ (push F).map g := by
    apply Hom.ext
    exact a.homEquiv_naturality_right f.f g.f
  exact ⟨Adjunction.leftAdjointOfEquiv e natural, Adjunction.adjunctionOfEquivLeft e natural⟩

variable {I : C ⥤ Center C} (i : Center.forget C ⊣ I)

/-- Central induction commutes with pushing through a tensor functor:
`Hom_{Z_F(D)}(P,F(I(V))) ≃ Hom_D(P,F(V))`. -/
def inductionHomEquiv (V : C) : (P ⟶ (push F).obj (I.obj V)) ≃ (P.1 ⟶ F.obj V) :=
  (adjointHomEquiv a P (I.obj V)).symm.trans
    ((i.homEquiv (adjointObj a P) V).symm.trans (a.homEquiv P.1 V))

theorem inductionHomEquiv_apply (V : C) (f : P ⟶ (push F).obj (I.obj V)) :
    inductionHomEquiv a P i V f = f.f ≫ F.map (i.counit.app V) := by
  change (a.homEquiv _ _) ((a.homEquiv _ _).symm f.f ≫ i.counit.app V) = _
  rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply]

include a i in
/-- A map to `F(I(V))` extends equivariantly across every relative central
map `j` for which the underlying map has a retraction. -/
theorem extend_induction {Q : RelativeCenter F} (j : P ⟶ Q) [IsSplitMono j.f]
    {V : C} (f : P ⟶ (push F).obj (I.obj V)) :
    ∃ g : Q ⟶ (push F).obj (I.obj V), j ≫ g = f := by
  let e := inductionHomEquiv a Q i V
  let t := inductionHomEquiv a P i V f
  let g := e.symm (retraction j.f ≫ t)
  refine ⟨g, (inductionHomEquiv a P i V).injective ?_⟩
  rw [inductionHomEquiv_apply]
  change (j.f ≫ g.f) ≫ F.map (i.counit.app V) = t
  rw [Category.assoc, ← inductionHomEquiv_apply a Q i V g]
  change j.f ≫ e (e.symm _) = t
  rw [Equiv.apply_symm_apply, IsSplitMono.id_assoc]

include a i in
/-- When `𝟙 → I(𝟙)` splits in the ordinary center, the relative unit is
injective with respect to maps which split after forgetting the crossing. -/
theorem extend_unit [IsSplitMono (i.unit.app (𝟙_ (Center C)))] {Q : RelativeCenter F}
    (j : P ⟶ Q) [IsSplitMono j.f] (f : P ⟶ 𝟙_ (RelativeCenter F)) :
    ∃ g : Q ⟶ 𝟙_ (RelativeCenter F), j ≫ g = f := by
  let u := (pushUnitIso F).hom ≫ (push F).map (i.unit.app (𝟙_ (Center C)))
  let : IsSplitMono u := inferInstanceAs
    (IsSplitMono ((pushUnitIso F).hom ≫ (push F).map (i.unit.app (𝟙_ (Center C)))))
  obtain ⟨h, hh⟩ := extend_induction a P i j (V := 𝟙_ C) (f ≫ u)
  exact ⟨h ≫ retraction u, by rw [← Category.assoc, hh, Category.assoc, IsSplitMono.id, Category.comp_id]⟩

include a i in
/-- Relative Maschke splitting: if `P` has a right dual in the relative center,
an ordinary retraction of `j : P → Q` gives an equivariant retraction,
provided the central induction unit splits. -/
theorem splitMono_of_forget [IsSplitMono (i.unit.app (𝟙_ (Center C)))] [HasRightDual P]
    {Q : RelativeCenter F} (j : P ⟶ Q) [IsSplitMono j.f] : IsSplitMono j := by
  let b := tensorLeftAdjunction P (Pᘁ)
  let e := (b.homEquiv P (𝟙_ _)).symm (ρ_ P).inv
  let t := (tensorLeft (Pᘁ)).map j
  let : IsSplitMono t.f := inferInstanceAs (IsSplitMono ((tensorLeft (Pᘁ).1).map j.f))
  obtain ⟨h, hh⟩ := extend_unit a _ i t e
  refine IsSplitMono.mk' ⟨b.homEquiv Q _ h ≫ (ρ_ P).hom, ?_⟩
  rw [← Category.assoc, ← b.homEquiv_naturality_left, show (tensorLeft (Pᘁ)).map j ≫ h = e from hh,
    Equiv.apply_symm_apply, Iso.inv_hom_id]

end CatLib.RelativeCenter
