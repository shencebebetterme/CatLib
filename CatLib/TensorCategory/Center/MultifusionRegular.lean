/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Morphisms of the Drinfeld centre of a multifusion category over an algebraically closed field
of characteristic zero are von Neumann regular.
-/
public import CatLib.TensorCategory.Center.Regular
public import CatLib.FusionCategory.Deformation.Weights

@[expose] public section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# Regularity of the Drinfeld centre of a multifusion category

A morphism `f` is von Neumann regular when `f ≫ g ≫ f = f` for some `g`.

Let `C` be a linear monoidal category with averaging data `d` (`CatLib.TensorCategory.Ocneanu.AveragingData`:
a finite frame of split objects with two-sided duals and weights satisfying the link
condition). For objects `X`, `Y` of the Drinfeld centre and a morphism `f` of `C` between
their underlying objects, put

`leftConj X Y f U = e_X(U)⁻¹ ≫ (f ▷ U) ≫ e_Y(U) : U ⊗ X ⟶ U ⊗ Y`

(`CatLib.TensorCategory.Center.leftConj`), a family natural in `U`, and let
`centerAverage d X Y f` be its weighted partial trace `d.avg`.

* `centerAverage_comm`: the average commutes with the half-braidings, by the sliding lemma
  `CatLib.TensorCategory.Ocneanu.AveragingData.slide`;
* `centerAverage_comp`: it is compatible with composition with morphisms of the centre;
* `centerAverage_map`: on a morphism of the centre it is composition with the natural
  endomorphism `d.zeta`.

A multifusion category over an algebraically closed field of characteristic zero has averaging
data with invertible `zeta` (`CatLib.TensorCategory.Ocneanu.exists_averagingData`), and its morphisms are
regular. Hence:

* `exists_comp_comp_eq_of_isMultifusion`: every morphism of the Drinfeld centre of a
  multifusion category over an algebraically closed field of characteristic zero is regular in
  the centre. The unit object need not be simple.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace CatLib.TensorCategory.Center
open CategoryTheory.Center

open CatLib.TensorCategory.Ocneanu

section Conj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : Center C)

/-- The conjugate of a morphism `f` of `C` between the underlying objects of two objects of the
centre by their half-braidings at `U`, on the left: `U ⊗ X ≅ X ⊗ U ⟶ Y ⊗ U ≅ U ⊗ Y`. -/
def leftConj (f : X.1 ⟶ Y.1) (U : C) :
    U ⊗ X.1 ⟶ U ⊗ Y.1 :=
  (X.2.β U).inv ≫ f ▷ U ≫ (Y.2.β U).hom

/-- The left conjugates of `f` are natural in `U`. -/
theorem leftConj_natural (f : X.1 ⟶ Y.1) {U U' : C} (g : U ⟶ U') :
    g ▷ X.1 ≫ leftConj X Y f U' = leftConj X Y f U ≫ g ▷ Y.1 := by
  dsimp only [leftConj]
  rw [← Category.assoc, ← CenterAveraging.halfBraiding_inv_naturality, Category.assoc,
    whisker_exchange_assoc, HalfBraiding.naturality]
  simp only [Category.assoc]

/-- The left conjugate of the underlying morphism of a morphism of the centre is that morphism,
whiskered. -/
theorem leftConj_map (φ : X ⟶ Y) (U : C) :
    leftConj X Y (φ.f) U = U ◁ φ.f := by
  dsimp only [leftConj]
  rw [Center.Hom.comm, Iso.inv_hom_id_assoc]

variable {X Y}

/-- Left conjugation is compatible with composition with morphisms of the centre on both
sides. -/
theorem leftConj_comp {X' Y' : Center C} (a : X' ⟶ X)
    (f : X.1 ⟶ Y.1) (c : Y ⟶ Y') (U : C) :
    leftConj X' Y' (a.f ≫ f ≫ c.f) U =
      U ◁ a.f ≫ leftConj X Y f U ≫ U ◁ c.f := by
  have ha : (X'.2.β U).inv ≫ a.f ▷ U =
      U ◁ a.f ≫ (X.2.β U).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Center.Hom.comm]
  dsimp only [leftConj]
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, Center.Hom.comm,
    reassoc_of% ha]
  simp only [Category.assoc]

variable (X Y)

/-- The left conjugate of `f` at a tensor product `U ⊗ W` is the left conjugate at `U`,
whiskered by `W` and conjugated by the half-braidings at `W`. -/
theorem leftConj_tensor (f : X.1 ⟶ Y.1) (U W : C) :
    (α_ U W X.1).inv ≫ leftConj X Y f (U ⊗ W) ≫ (α_ U W Y.1).hom =
      U ◁ (X.2.β W).inv ≫ (α_ U X.1 W).inv ≫ leftConj X Y f U ▷ W ≫
        (α_ U Y.1 W).hom ≫ U ◁ (Y.2.β W).hom := by
  dsimp only [leftConj]
  rw [HalfBraiding.monoidal, CenterAveraging.halfBraiding_tensor_inv]
  simp

end Conj

section Average

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

/-- The average of a morphism `f` of `C` between the underlying objects of two objects of the
centre with respect to averaging data `d`: the weighted partial trace of the left conjugates
of `f`. -/
def centerAverage (X Y : Center C) (f : X.1 ⟶ Y.1) :
    X.1 ⟶ Y.1 :=
  d.avg (leftConj X Y f)

/-- The average of a morphism commutes with the half-braidings: it is a morphism of the
centre. -/
theorem centerAverage_comm (X Y : Center C) (f : X.1 ⟶ Y.1)
    (W : C) :
    centerAverage d X Y f ▷ W ≫ (Y.2.β W).hom =
      (X.2.β W).hom ≫ W ◁ centerAverage d X Y f := by
  have h := d.slide W (leftConj X Y f) (fun g => leftConj_natural X Y f g)
  have h2 : (fun U : C => (α_ U W X.1).inv ≫ leftConj X Y f (U ⊗ W) ≫
        (α_ U W Y.1).hom) =
      fun U : C => U ◁ (X.2.β W).inv ≫
        (fun U' : C => (fun U'' : C => (α_ U'' X.1 W).inv ≫
          leftConj X Y f U'' ▷ W ≫ (α_ U'' Y.1 W).hom) U' ≫
            U' ◁ (Y.2.β W).hom) U := by
    funext U
    rw [leftConj_tensor]
    simp only [Category.assoc]
  rw [h2, d.avg_comp_left, d.avg_comp_right, d.avg_whiskerRight] at h
  dsimp only [centerAverage]
  rw [← h, Iso.hom_inv_id_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The average is compatible with composition with morphisms of the centre on both sides. -/
theorem centerAverage_comp {X Y X' Y' : Center C} (a : X' ⟶ X)
    (f : X.1 ⟶ Y.1) (c : Y ⟶ Y') :
    centerAverage d X' Y' (a.f ≫ f ≫ c.f) =
      a.f ≫ centerAverage d X Y f ≫ c.f := by
  have h : leftConj X' Y' (a.f ≫ f ≫ c.f) =
      fun U : C => U ◁ a.f ≫
        (fun U' : C => leftConj X Y f U' ≫ U' ◁ c.f) U := by
    funext U
    exact leftConj_comp a f c U
  dsimp only [centerAverage]
  rw [h, d.avg_comp_left, d.avg_comp_right]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On the underlying morphism of a morphism of the centre the average is composition with the
natural endomorphism `zeta` of the averaging data. -/
theorem centerAverage_map {X Y : Center C} (φ : X ⟶ Y) :
    centerAverage d X Y (φ.f) = φ.f ≫ d.zeta Y.1 := by
  have h : leftConj X Y (φ.f) =
      fun U : C => U ◁ φ.f ≫ (fun U' : C => 𝟙 (U' ⊗ Y.1)) U := by
    funext U
    rw [leftConj_map]
    exact (Category.comp_id _).symm
  dsimp only [centerAverage]
  rw [h, d.avg_comp_left, d.zeta_eq_avg]

/-- Von Neumann regularity passes to the Drinfeld centre along averaging data with invertible
`zeta`: if every morphism `f` of `C` has a `g` with `f ≫ g ≫ f = f`, then so does every
morphism of the Drinfeld centre. -/
theorem exists_comp_comp_eq_of_averagingData (hd : ∀ B : C, IsIso (d.zeta B))
    (hreg : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f)
    {X Y : Center C} (φ : X ⟶ Y) : ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨g, hg⟩ := hreg (φ.f)
  let E : Y ⟶ X := Center.Hom.mk (centerAverage d Y X g) (centerAverage_comm d Y X g)
  let Z : Y ⟶ Y := Center.Hom.mk (d.zeta Y.1) (fun W => by
    have h := centerAverage_comm d Y Y (Center.Hom.f (𝟙 Y)) W
    rw [centerAverage_map, Center.id_f, Category.id_comp] at h
    exact h)
  have hZ : IsIso ((Center.forget C).map Z) := hd _
  have hZ' : IsIso Z := isIso_of_reflects_iso Z (Center.forget C)
  have h1 : φ ≫ E ≫ φ = φ ≫ Z := by
    apply Center.ext
    change φ.f ≫ centerAverage d Y X g ≫ φ.f = φ.f ≫ d.zeta Y.1
    rw [← centerAverage_comp, hg, centerAverage_map]
  have h2 : (E ≫ φ) ≫ Z = Z ≫ E ≫ φ := by
    apply (Center.forget _).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    exact d.zeta_naturality _
  have h3 : inv Z ≫ E ≫ φ = (E ≫ φ) ≫ inv Z := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨inv Z ≫ E, ?_⟩
  calc φ ≫ (inv Z ≫ E) ≫ φ = φ ≫ inv Z ≫ E ≫ φ := by rw [Category.assoc]
    _ = (φ ≫ E ≫ φ) ≫ inv Z := by rw [h3, Category.assoc, Category.assoc, Category.assoc]
    _ = φ := by rw [h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Average

section Multifusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [AdmitsMultifusion k C]

include k in
/-- **Regularity of the Drinfeld centre of a multifusion category.** Let `C` be a multifusion
category over an algebraically closed field of characteristic zero; the unit object need not
be simple. Then for every morphism `φ` of the Drinfeld centre of `C` there is a morphism `ψ`
of the centre with `φ ≫ ψ ≫ φ = φ`. -/
theorem exists_comp_comp_eq_of_isMultifusion {A B : Center C} (φ : A ⟶ B) :
    ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨d, hd⟩ := exists_averagingData k C
  have hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
    obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
    exact fun f => exists_comp_comp_eq_of_isSemisimple k f
  exact exists_comp_comp_eq_of_averagingData d hd hreg φ

end Multifusion

end CatLib.TensorCategory.Center
