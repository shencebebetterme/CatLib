/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The central functor of a collage.
-/
public import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors
public import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Mixing.Gray
public import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Mixing.HalfBraidings

@[expose] public section
/-! # Central functors of collages -/

universe w u v₁ u₁

open CategoryTheory HigherFusion MonoidalCategory

namespace FurtherProofs.GrayCategories

open Cells (centralCore CentralCore unitIso mulIso compatIso halfAlong)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E}
  (Ψ : X ⟶ Y)

/-- The functors to the endomorphisms of the units. -/
def collageFn (i : ι × Bool) : E ⥤ (collage Ψ.functor).EndUnit i :=
  match (motive := ∀ b, E ⥤ (collage Ψ.functor).EndUnit (i.1, b)) i.2 with
  | true => Y.central.fn i.1
  | false => X.central.fn i.1

/-- The comparisons of the identities with the values at the unit. -/
def collageUnitIso (i : ι × Bool) : 𝟙 ((collage Ψ.functor).unit i) ≅ (collageFn Ψ i).obj (𝟙_ E) :=
  match (motive := ∀ b, 𝟙 ((collage Ψ.functor).unit (i.1, b)) ≅
    (collageFn Ψ (i.1, b)).obj (𝟙_ E)) i.2 with
  | true => unitIso Y.central i.1
  | false => unitIso X.central i.1

/-- The comparisons of the composites of values with the values at tensor products. -/
def collageMulIso (i : ι × Bool) (e e' : E) :
    (collageFn Ψ i).obj e ≫ (collageFn Ψ i).obj e' ≅ (collageFn Ψ i).obj (e ⊗ e') :=
  match (motive := ∀ b, (collageFn Ψ (i.1, b)).obj e ≫ (collageFn Ψ (i.1, b)).obj e' ≅
    (collageFn Ψ (i.1, b)).obj (e ⊗ e')) i.2 with
  | true => mulIso Y.central i.1 e e'
  | false => mulIso X.central i.1 e e'

/-- The half-braidings. -/
def collageHalf (e : E) {i j : ι × Bool} : (x : (collage Ψ.functor).hom i j) →
    (((collage Ψ.functor).actRight x).obj ((collageFn Ψ i).obj e) ≅
      ((collage Ψ.functor).actLeft x).obj ((collageFn Ψ j).obj e)) :=
  match (motive := ∀ c b, (x : (collage Ψ.functor).hom (i.1, b) (j.1, c)) →
    (((collage Ψ.functor).actRight x).obj ((collageFn Ψ (i.1, b)).obj e) ≅
      ((collage Ψ.functor).actLeft x).obj ((collageFn Ψ (j.1, c)).obj e))) j.2, i.2 with
  | true, true => fun x => Y.central.halfBraiding e (i := i.1) (j := j.1) x
  | true, false => fun x =>
    eqToIso (Functor.congr_obj ((collageProj Ψ.functor).actRight_comp_fn x) _) ≪≫
      halfAlong Ψ e (collageObj Ψ.functor (i.1, false) (j.1, true) x)
  | false, false => fun x => X.central.halfBraiding e (i := i.1) (j := j.1) x
  | false, true => fun x => ofEmpty (k := k) x

/-- The half-braiding of an object of the source past one of the target. -/
theorem cell_collageHalf (e : E) {i j : ι} (x : (collage Ψ.functor).hom (i, false) (j, true)) :
    Cells.cell (collageHalf Ψ e x).hom =
      Cells.cell (halfAlong Ψ e (collageObj Ψ.functor _ _ x)).hom :=
  (Cells.cell_comp (B := Y.toGrayCat.hom i j) _ _).trans ((congrArg (· * _) (Cells.cell_eqToHom
    (Functor.congr_obj ((collageProj Ψ.functor).actRight_comp_fn x) _))).trans (one_mul _))

/-- The data of the central functor. -/
def collageCore : CentralCore (collage Ψ.functor) E where
  fn := collageFn Ψ
  linear i :=
    match i with
    | (i, true) => Y.central.linear i
    | (i, false) => X.central.linear i
  unit := collageUnitIso Ψ
  mul := collageMulIso Ψ
  natural_left i {_ _} a e :=
    match i with
    | (i, true) => (centralCore Y.central).natural_left i a e
    | (i, false) => (centralCore X.central).natural_left i a e
  natural_right i e {_ _} a :=
    match i with
    | (i, true) => (centralCore Y.central).natural_right i e a
    | (i, false) => (centralCore X.central).natural_right i e a
  associative i e e' e'' :=
    match i with
    | (i, true) => (centralCore Y.central).associative i e e' e''
    | (i, false) => (centralCore X.central).associative i e e' e''
  unit_left i e :=
    match i with
    | (i, true) => (centralCore Y.central).unit_left i e
    | (i, false) => (centralCore X.central).unit_left i e
  unit_right i e :=
    match i with
    | (i, true) => (centralCore Y.central).unit_right i e
    | (i, false) => (centralCore X.central).unit_right i e
  braided i e e' :=
    match i with
    | (i, true) => (centralCore Y.central).braided i e e'
    | (i, false) => (centralCore X.central).braided i e e'
  half e {_ _} := collageHalf Ψ e
  half_natural e {i j x y} f :=
    match j, i, x, y, f with
    | (_, true), (_, true), _, _, f => (centralCore Y.central).half_natural e f
    | (_, true), (_, false), x, y, f => by
      rw [cell_collageHalf, cell_collageHalf]
      exact Cells.halfAlong_natural Ψ e f
    | (_, false), (_, false), _, _, f => (centralCore X.central).half_natural e f
  half_tensor e {i j l} x y :=
    match l, j, i, x, y with
    | (_, true), (_, true), (_, true), x, y => (centralCore Y.central).half_tensor e x y
    | (_, true), (_, true), (_, false), x, y => by
      rw [cell_collageHalf, cell_collageHalf]
      exact Cells.halfAlong_tensor Ψ e x y
    | (_, true), (_, false), (_, false), x, y => by
      rw [cell_collageHalf, cell_collageHalf]
      exact Cells.halfAlong_obj_tensor Ψ e x y
    | (_, false), (_, false), (_, false), x, y => (centralCore X.central).half_tensor e x y
  half_hom {_ _} a {i j} x :=
    match j, i, x with
    | (_, true), (_, true), x => (centralCore Y.central).half_hom a x
    | (_, true), (_, false), x => by
      rw [cell_collageHalf, cell_collageHalf]
      exact Cells.halfAlong_hom Ψ a x
    | (_, false), (_, false), x => (centralCore X.central).half_hom a x
  half_mul e e' {i j} x :=
    match j, i, x with
    | (_, true), (_, true), x => (centralCore Y.central).half_mul e e' x
    | (_, true), (_, false), x => by
      rw [cell_collageHalf, cell_collageHalf, cell_collageHalf]
      exact (Cells.halfAlong_mul Ψ e e' x).trans (congrArg (Cells.right · _ * _ * _)
        (Functor.congr_obj ((collageProj Ψ.functor).actRight_comp_fn x) _).symm)
    | (_, false), (_, false), x => (centralCore X.central).half_mul e e' x

/-- The collage with its central functor. -/
def collageCat : CentralCat.{w, u} k (ι × Bool) E where
  toGrayCat := collage Ψ.functor
  central := (collageCore Ψ).toCentralFunctor

end FurtherProofs.GrayCategories
