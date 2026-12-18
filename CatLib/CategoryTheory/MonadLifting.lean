/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:16:50 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import CatLib.CategoryTheory.MonadSections

/-! # Lifting an adjunction between categories of monad algebras

Bruguières, Lack and Virelizier, Theorem 3.13. The two equations expressing
compatibility with unit and counit force the mate to be the inverse.
-/

@[expose] public section
namespace CatLib.MonadAlgebras
open CategoryTheory Category
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]
  {T : Monad C} {S : Monad D} {L : C ⥤ D} {R : D ⥤ C}

@[ext]
structure Lifting (T : Monad C) (S : Monad D) (L : C ⥤ D) where
  cell : L ⋙ S.toFunctor ⟶ T.toFunctor ⋙ L
  unit (X : C) : S.η.app (L.obj X) ≫ cell.app X = L.map (T.η.app X)
  mul (X : C) : S.μ.app (L.obj X) ≫ cell.app X =
    S.map (cell.app X) ≫ cell.app (T.obj X) ≫ L.map (T.μ.app X)

namespace Lifting
variable (z : Lifting T S L) (a : L ⊣ R)

@[reassoc]
theorem natural {X Y : C} (f : X ⟶ Y) :
    S.map (L.map f) ≫ z.cell.app Y = z.cell.app X ≫ L.map (T.map f) :=
  z.cell.naturality f

def functor : T.Algebra ⥤ S.Algebra where
  obj M :=
    { A := L.obj M.A
      a := z.cell.app M.A ≫ L.map M.a
      unit := by rw [← assoc,z.unit,← L.map_comp,M.unit]; exact L.map_id _
      assoc := by
        rw [← assoc,z.mul,assoc,assoc,← L.map_comp,M.assoc,L.map_comp,
          Functor.map_comp,assoc,z.natural_assoc] }
  map f :=
    { f := L.map f.f
      h := by dsimp only; rw [z.natural_assoc,assoc,← L.map_comp,← L.map_comp,f.h] }
  map_id M := S.forget.map_injective (L.map_id _)
  map_comp f g := S.forget.map_injective (L.map_comp f.f g.f)

structure Paired (w : Lifting S T R) : Prop where
  counit (Y : D) : z.cell.app (R.obj Y) ≫ L.map (w.cell.app Y) ≫ a.counit.app (S.obj Y) =
    S.map (a.counit.app Y)
  unit (X : C) : T.map (a.unit.app X) ≫ w.cell.app (L.obj X) ≫ R.map (z.cell.app X) =
    a.unit.app (T.obj X)

variable {z a} {w : Lifting S T R}

def Paired.adjunction (p : z.Paired a w) : z.functor ⊣ w.functor where
  unit :=
    { app X :=
        { f := a.unit.app X.A
          h := by
            change T.map _ ≫ w.cell.app _ ≫ R.map (z.cell.app _ ≫ L.map X.a) =
              X.a ≫ a.unit.app X.A
            erw [Functor.map_comp,← assoc,← assoc,assoc (T.map _),p.unit,a.unit_naturality] }
      naturality _ _ f := T.forget.map_injective (a.unit_naturality f.f).symm }
  counit :=
    { app Y :=
        { f := a.counit.app Y.A
          h := by
            change S.map _ ≫ Y.a =
              (z.cell.app _ ≫ L.map (w.cell.app _ ≫ R.map Y.a)) ≫ a.counit.app Y.A
            erw [Functor.map_comp,assoc,assoc,a.counit_naturality Y.a,← assoc,← assoc,
              assoc (z.cell.app _),p.counit] }
      naturality _ _ f := S.forget.map_injective (a.counit_naturality f.f) }
  left_triangle_components X := S.forget.map_injective (a.left_triangle_components X.A)
  right_triangle_components Y := T.forget.map_injective (a.right_triangle_components Y.A)

abbrev rev (a : L ⊣ R) (w : Lifting S T R) : T.toFunctor ⋙ L ⟶ L ⋙ S.toFunctor :=
  (mateEquiv (G := T.toFunctor) (H := S.toFunctor) a a).symm w.cell

theorem rev_app (a : L ⊣ R) (w : Lifting S T R) (X : C) :
    (rev a w).app X = L.map (T.map (a.unit.app X)) ≫ L.map (w.cell.app (L.obj X)) ≫
      a.counit.app (S.obj (L.obj X)) := by
  simp [rev,mateEquiv]

theorem Paired.cell_rev (p : z.Paired a w) : z.cell ≫ rev a w = 𝟙 _ := by
  ext X
  erw [NatTrans.comp_app,rev_app,← assoc,← z.natural,assoc,p.counit (L.obj X),← Functor.map_comp,
    a.left_triangle_components]
  exact S.toFunctor.map_id _

theorem Paired.rev_cell (p : z.Paired a w) : rev a w ≫ z.cell = 𝟙 _ := by
  ext X
  erw [NatTrans.comp_app,rev_app,assoc,assoc,← a.counit_naturality (z.cell.app X),← assoc,← assoc,
    ← L.map_comp,← L.map_comp,assoc,p.unit,a.left_triangle_components]
  rfl

theorem Paired.invertible (p : z.Paired a w) : IsIso z.cell :=
  ⟨rev a w,p.cell_rev,p.rev_cell⟩

theorem Paired.unique (p : z.Paired a w) {u : Lifting S T R} (q : z.Paired a u) : w = u := by
  have := p.invertible
  apply Lifting.ext
  apply (mateEquiv (G := T.toFunctor) (H := S.toFunctor) a a).symm.injective
  exact (cancel_epi z.cell).mp (p.cell_rev.trans q.cell_rev.symm)

variable (z a) [IsIso z.cell]

noncomputable def mate : R ⋙ T.toFunctor ⟶ S.toFunctor ⋙ R :=
  mateEquiv (G := T.toFunctor) (H := S.toFunctor) a a (inv z.cell)

@[reassoc]
theorem mate_counit (Y : D) :
    z.cell.app (R.obj Y) ≫ L.map ((mate z a).app Y) ≫ a.counit.app (S.obj Y) =
      S.map (a.counit.app Y) := by
  erw [mate,mateEquiv_counit a a (G := T.toFunctor) (H := S.toFunctor) (inv z.cell) Y,
    ← assoc,← NatTrans.comp_app,IsIso.hom_inv_id,NatTrans.id_app,id_comp]

theorem unit_mate (X : C) :
    T.map (a.unit.app X) ≫ (mate z a).app (L.obj X) ≫ R.map (z.cell.app X) =
      a.unit.app (T.obj X) := by
  erw [mate,← assoc,unit_mateEquiv a a (G := T.toFunctor) (H := S.toFunctor) (inv z.cell) X,
    assoc,← R.map_comp,← NatTrans.comp_app,IsIso.inv_hom_id,NatTrans.id_app,R.map_id,comp_id]
  rfl

noncomputable def rightLift : Lifting S T R where
  cell := z.mate a
  unit Y := by
    apply (a.homEquiv _ _).symm.injective
    change L.map (_ ≫ _) ≫ a.counit.app _ = L.map _ ≫ a.counit.app _
    erw [L.map_comp,assoc,← z.unit,assoc,z.mate_counit a Y,a.counit_naturality]
    exact (S.η.naturality (a.counit.app Y)).symm
  mul Y := by
    apply (a.homEquiv _ _).symm.injective
    change L.map (_ ≫ _) ≫ a.counit.app _ = L.map (_ ≫ _ ≫ _) ≫ a.counit.app _
    apply (cancel_epi (z.cell.app (T.obj (R.obj Y)))).mp
    apply (cancel_epi (S.map (z.cell.app (R.obj Y)))).mp
    simp only [L.map_comp,assoc]
    erw [
      ← assoc _ (L.map (T.μ.app _)),← assoc _ (_ ≫ L.map (T.μ.app _)),← z.mul,
      assoc,z.mate_counit a Y,a.counit_naturality (S.μ.app Y),
      ← z.natural_assoc ((z.mate a).app Y),z.mate_counit_assoc a (S.obj Y),
      ← assoc _ (S.map (a.counit.app _)),← assoc _ (_ ≫ S.map (a.counit.app _)),
      ← Functor.map_comp,← Functor.map_comp,z.mate_counit a Y]
    exact (S.μ.naturality (a.counit.app Y)).symm

theorem paired_rightLift : z.Paired a (z.rightLift a) :=
  ⟨z.mate_counit a,z.unit_mate a⟩

theorem lift_iff (z : Lifting T S L) (a : L ⊣ R) :
    (∃! w, z.Paired a w) ↔ IsIso z.cell := by
  constructor
  · rintro ⟨_,p,_⟩
    exact p.invertible
  · intro h
    exact ⟨z.rightLift a,z.paired_rightLift a,fun _ q => q.unique (z.paired_rightLift a)⟩

end Lifting
end CatLib.MonadAlgebras
