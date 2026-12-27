/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:33:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardRebase
public import CatLib.FusionCategory.Grading.PicardRestriction
public import CatLib.FusionCategory.Grading.PicardReassociationTorsor

/-!
# Component comparisons on a prescribed chain of degrees

The square for three ordinary products also holds after choosing names
for both intermediate degrees and the final degree. This specializes to
the square for the ordinary binary operation on the neutral category.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits FiniteSemisimpleBimoduleCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [FusionCategory k A] [FusionCategory k B]
    (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence] [e.Linear k]
    (P : PicardMultiplication k G A) (Q : PicardMultiplication k G B)

variable {P Q e} {a : P.Reassociation} {b : Q.Reassociation}

theorem CompatibleReassociation.reindex_standard (h : P.CompatibleReassociation a) (i j l : G) :
    (h.reindex (rfl : i*j = _) (rfl : j*l = _) (mul_assoc i j l) rfl).choose = a i j l := by
  apply Iso.ext
  ext ⟨X,Y,Z⟩
  apply (P.tag (i*(j*l))).map_injective
  let t := h.reindex (rfl : i*j = _) (rfl : j*l = _) (mul_assoc i j l) rfl
  have w := t.choose_spec.2 X Y Z
  have m := (P.comparisons a).reassociation.map_id ((P.products.functor i j).obj (X,Y))
    ((P.tag l).obj Z)
  have n := (P.comparisons a).reassociation.map_id ((P.tag i).obj X)
    ((P.products.functor j l).obj (Y,Z))
  have u := ((congrArg (· ≫ _) m.symm).trans w).trans
    (congrArg (_ ≫ ·) (congrArg (· ≫ _) n))
  erw [Category.id_comp,Category.id_comp,Category.comp_id,P.tag_reassociate] at u
  exact (cancel_epi _).mp u

namespace ProductMap
variable (j : P.ProductMap Q) (ha : P.CompatibleReassociation a)
    (hb : Q.CompatibleReassociation b)

theorem intertwines_reindex (w : j.Intertwines a b) {i h l x y z : G}
    (p : i*h = x) (q : h*l = y) (r : x*l = z) (s : i*y = z)
    (X : (P.piece i).carrier) (Y : (P.piece h).carrier) (Z : (P.piece l).carrier) :
    (j.F z).map ((ha.reindex p q r s).choose.hom.app (X,Y,Z)) ≫
        (j.appTo s X ((P.multiplyTo q).obj (Y,Z))).hom ≫
          ((Q.productTo s).tensor.obj.second ((j.F i).obj X)).map (j.appTo q Y Z).hom =
      (j.appTo r ((P.multiplyTo p).obj (X,Y)) Z).hom ≫
        ((Q.productTo r).tensor.obj.first ((j.F l).obj Z)).map (j.appTo p X Y).hom ≫
          (hb.reindex p q r s).choose.hom.app ((j.F i).obj X,(j.F h).obj Y,(j.F l).obj Z) := by
  subst x y
  subst s
  rw [ha.reindex_standard,hb.reindex_standard]
  exact w i h l X Y Z

theorem total_isEquivalence (he : ∀ g : G, (j.F g).IsEquivalence) : j.total.IsEquivalence := by
  let := he
  let H (g : G) := j.F g ⋙ Q.tag g
  let : j.total.Full := OrthogonalSum.fold_full (D := fun g => (P.piece g).carrier) H
    (fun x y f h => OrthogonalSum.orthogonal f h)
  let : j.total.EssSurj := {
    mem_essImage := by
      rintro ⟨g,X⟩
      exact ⟨(P.tag g).obj ((j.F g).objPreimage X),
        ⟨(Q.tag g).mapIso ((j.F g).objObjPreimageIso X)⟩⟩ }
  exact {}

end ProductMap
end CatLib.PicardMultiplication
