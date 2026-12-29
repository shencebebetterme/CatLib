/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:36:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNerveLabels
public import CatLib.CategoryTheory.Monoidal.NerveTransport

/-! # Projection of the full Picard nerve from arbitrary edge labels
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open CategoricalGroup MonoidalSimplex
attribute [local instance] positiveMonoidal
variable (nd : IsMugerNondegenerate C) {B : Type*} [Category* B] [MonoidalCategory B]
    (F : B ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F] {n : ℕ}
local notation "Δ" => pentagon k C
local notation "Ω" => BrauerPicard.pentagon k C

variable [F.Full] [F.Faithful]

theorem existsUnique_triangle {X Y Z : B} {M N L : PicardModule k C} (t : Pairing M N L)
    (a : F.obj X ⟶ M) (b : F.obj Y ⟶ N) (c : F.obj Z ⟶ L) :
    ∃! v : X ⊗ Y ⟶ Z, CarriesTriangle nd F v t a b c := by
  let := monoidal k C nd
  exact MonoidalSimplex.existsUnique_triangle F (sectorHom nd t) a b c

omit [F.Full] in
theorem square_of_cell {M N X Q R Y : PicardModule k C} {t : Pairing M N X}
    {s : Pairing X Q Y} {v : Pairing N Q R} {w : Pairing M R Y}
    {M' N' X' Q' R' Y' : B}
    {a : M' ⊗ N' ⟶ X'} {b : X' ⊗ Q' ⟶ Y'} {c : N' ⊗ Q' ⟶ R'} {d : M' ⊗ R' ⟶ Y'}
    {m : F.obj M' ⟶ M} {n : F.obj N' ⟶ N} {x : F.obj X' ⟶ X}
    {q : F.obj Q' ⟶ Q} {r : F.obj R' ⟶ R} {y : F.obj Y' ⟶ Y}
    (ha : CarriesTriangle nd F a t m n x) (hb : CarriesTriangle nd F b s x q y)
    (hc : CarriesTriangle nd F c v n q r) (hd : CarriesTriangle nd F d w m r y)
    (i : BrauerPicard.Cell t.val s.val v.val w.val) :
    a ▷ Q' ≫ b = (α_ M' N' Q').hom ≫ M' ◁ c ≫ d := by
  let := monoidal k C nd
  apply MonoidalSimplex.square_of_map F
  exact MonoidalSimplex.square_of_change ha hb hc hd (sectorHom_square nd t s v w i)

/-- Every edge of a Picard simplex is given an arbitrary representative
in the base and an identification of its sector. -/
structure Naming (y : (pentagon k C).Simplex (Fin (n+1))) where
  edge : ∀ {i j : Fin (n+1)}, i ≤ j → B
  name : ∀ {i j : Fin (n+1)} (p : i ≤ j), F.obj (edge p) ⟶ y.edge i j p

namespace Naming
variable {F} {y : (pentagon k C).Simplex (Fin (n+1))} (a : Naming F y)

/-- Once the names are fixed the projection of each triangle is forced.
The cell identities give all the associativity squares. -/
def projected : MonoidalSimplex B n where
  edge := a.edge
  triangle p q := (existsUnique_triangle nd F (y.triangle p q) (a.name p) (a.name q)
    (a.name (p.trans q))).choose
  square p q r := square_of_cell nd F
    (existsUnique_triangle nd F (y.triangle p q) (a.name p) (a.name q)
      (a.name (p.trans q))).choose_spec.1
    (existsUnique_triangle nd F (y.triangle (p.trans q) r) (a.name (p.trans q)) (a.name r)
      (a.name ((p.trans q).trans r))).choose_spec.1
    (existsUnique_triangle nd F (y.triangle q r) (a.name q) (a.name r)
      (a.name (q.trans r))).choose_spec.1
    (existsUnique_triangle nd F (y.triangle p (q.trans r)) (a.name p) (a.name (q.trans r))
      (a.name (p.trans (q.trans r)))).choose_spec.1
    (y.tetrahedron p q r)

def labelled : LabelledSimplex nd F n where
  base := a.projected nd
  source := y
  name := a.name
  square p q := (existsUnique_triangle nd F (y.triangle p q) (a.name p) (a.name q)
    (a.name (p.trans q))).choose_spec.1

/-- Restriction of edge names to a face. -/
def face {y : (pentagon k C).Simplex (Fin (n+2))} (a : Naming F y) (i : Fin (n+2)) :
    Naming F (y.pullback Δ i.succAboveOrderEmb.toOrderHom) where
  edge p := a.edge (i.succAboveOrderEmb.monotone p)
  name p := a.name (i.succAboveOrderEmb.monotone p)

theorem labelled_face {y : (pentagon k C).Simplex (Fin (n+2))} (a : Naming F y) (i : Fin (n+2)) :
    (a.face i).labelled nd = (a.labelled nd).face i := rfl

def scale {y : (pentagon k C).Simplex (Fin 4)} (a : Naming F y) (z : kˣ) :
    Naming F (y.scale z) := ⟨a.edge,a.name⟩

theorem labelled_scale {y : (pentagon k C).Simplex (Fin 4)} (a : Naming F y) (z : kˣ) :
    (a.scale z).labelled nd = (a.labelled nd).scale z := rfl

end Naming

/-- Specifying arbitrary names for the edges of an actual simplex
is equivalent to specifying a labelled simplex over the base nerve.
No choices of multiplication or comparison are dropped. -/
def labelledEquiv (n : ℕ) :
    (Σ y : (pentagon k C).Simplex (Fin (n+1)), Naming F y) ≃ LabelledSimplex nd F n where
  toFun v := v.2.labelled nd
  invFun x := ⟨x.source,x.base.edge,x.name⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨e,t,h⟩,y,r,s⟩
    let a : Naming F y := ⟨e,r⟩
    have u : @(a.projected nd).triangle = @t := by
      funext i j l p q
      exact (existsUnique_triangle nd F (y.triangle p q) (r p) (r q) (r (p.trans q))).unique
        ((a.labelled nd).square p q) (s p q)
    have eq : a.projected nd = ⟨e,t,h⟩ := by
      have same (v : ∀ {i j l : Fin (n+1)} (p : i ≤ j) (q : j ≤ l),
          e p ⊗ e q ⟶ e (p.trans q)) (w) (z : @v = @t) :
          (⟨e,v,w⟩ : MonoidalSimplex B n) = ⟨e,t,h⟩ := by subst v; rfl
      exact same (a.projected nd).triangle (a.projected nd).square u
    change a.labelled nd = _
    exact by
      have ext (x x' : LabelledSimplex nd F n) (b : x.base = x'.base)
          (p : x.source = x'.source) (q : HEq (@x.name) (@x'.name)) : x = x' := by
        cases x; cases x'; cases b; cases p; cases q; rfl
      exact ext _ _ eq rfl HEq.rfl

/-- Every Picard simplex occurs in the labelled nerve. -/
theorem label_surjective [F.EssSurj] (y : (pentagon k C).Simplex (Fin (n+1))) :
    ∃ x : LabelledSimplex nd F n, x.source = y := by
  let a : Naming F y :=
    ⟨fun p => F.objPreimage (y.edge _ _ p),fun p => (F.objObjPreimageIso _).hom⟩
  exact ⟨a.labelled nd,rfl⟩

end CatLib.PicardModule
