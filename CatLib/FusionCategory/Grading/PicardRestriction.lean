/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:48:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardHomogeneous
public import CatLib.FusionCategory.Grading.RegularNeutral

/-!
# Restriction of the product diagram to a component

Transport the intermediate and final degrees in a triple independently.
For `g = h = l = 1` this puts all four binary products in the same
category. The resulting comparison remembers the actual associator
in the orthogonal sum, including the maps identifying the tags.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P : PicardMultiplication k G B} {a : P.Reassociation}
    (h : P.CompatibleReassociation a)

include h in
/-- Reindex the two intermediate products and their common target. The
four equivariance squares and the comparison with the total category
are preserved together. -/
theorem CompatibleReassociation.reindex {i j l x y z : G} (p : i*j = x) (q : j*l = y)
    (r : x*l = z) (s : i*y = z) :
    ∃ b : (P.productTo p).tensor.obj.tripleLeft (P.productTo r).tensor.obj ≅
        (P.productTo q).tensor.obj.tripleRight (P.productTo s).tensor.obj,
      BalancedBifunctor.IsReassociation (P.productTo p).outer (P.productTo r).outer
        (P.productTo q).outer (P.productTo s).outer b ∧
      ∀ (X : (P.piece i).carrier) (Y : (P.piece j).carrier) (Z : (P.piece l).carrier),
        (P.comparisons a).reassociation.right ((P.tagProductIso p).hom.app (X,Y)) ((P.tag l).obj Z) ≫
            (P.tagProductIso r).hom.app ((P.multiplyTo p).obj (X,Y), Z) ≫
              (P.tag z).map (b.hom.app (X,Y,Z)) =
          (P.comparisons a).reassociation.α ((P.tag i).obj X) ((P.tag j).obj Y) ((P.tag l).obj Z) ≫
            (P.comparisons a).reassociation.left ((P.tag i).obj X) ((P.tagProductIso q).hom.app (Y,Z)) ≫
              (P.tagProductIso s).hom.app (X,(P.multiplyTo q).obj (Y,Z)) := by
  subst x y
  subst s
  refine ⟨a i j l, h i j l, ?_⟩
  intro X Y Z
  have m := (P.comparisons a).reassociation.map_id ((P.products.functor i j).obj (X,Y))
    ((P.tag l).obj Z)
  have n := (P.comparisons a).reassociation.map_id ((P.tag i).obj X)
    ((P.products.functor j l).obj (Y,Z))
  refine (congrArg (· ≫ _) m).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (· ≫ _) n.symm))
  erw [Category.id_comp, Category.id_comp]
  exact (Category.comp_id _).symm

section Neutral
open BalancedBifunctor
variable {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
    {A : TensorReassociation H} {D : A.GradedStructure k G}

/-- A neutral chart with the regular bimodule structure yields a tensor
marking for every corrected associator. -/
def neutralOfRegular (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k B B)
    (e : M = FiniteSemisimpleBimoduleCategory.regular k B)
    (Q : BimoduleTensorProduct.{u,u+1} k B B B M.carrier M.carrier M.carrier)
    (b : Q.tensor.obj.tripleLeft Q.tensor.obj ≅ Q.tensor.obj.tripleRight Q.tensor.obj)
    (c : IsReassociation Q.outer Q.outer Q.outer Q.outer b)
    (J : M.carrier ⥤ H) [J.Linear k] [J.Full] [J.Faithful] [J.Additive]
    (n : ∀ X, D.grade (J.obj X) = 1) (ex : ∀ X, D.grade X = 1 → J.essImage X)
    (p : (reassociation b).Comparison A J) (j : D.Correction) :
    (D.rescaled j.val).NeutralTensor B := by
  subst M
  exact Q.neutralTensor j b (fun X Y Z W => c.right W X Y Z) n p ex

end Neutral

/-- The neutral tensor equivalence is forced by regularity, right linearity
and the corrected pentagon. No separate identification of the neutral
tensor product is required. -/
def CompatibleReassociation.neutralTensor (j : (P.homogeneousGrading a).Correction) :
    ((P.homogeneousGrading a).rescaled j.val).NeutralTensor B := by
  let e : (1 : G) * 1 = 1 := one_mul 1
  let b := (h.reindex e e e e).choose
  have hb := (h.reindex e e e e).choose_spec
  let p : (BalancedBifunctor.reassociation b).Comparison (P.comparisons a).reassociation
      (P.tag 1) := {
    μ X Y := (P.tagProductIso e).app (X,Y)
    natural := by
      intro X X' Y Y' f g
      exact (congrArg (· ≫ _) (P.presentation_map a f g)).trans
        ((P.tagProductIso e).hom.naturality (f ×ₘ g))
    assoc := hb.2 }
  exact neutralOfRegular (P.piece 1) P.one (P.productTo e) b hb.1 (P.tag 1)
    (fun _ => rfl) ((P.presentation a).exhaustive 1) p j

end CatLib.PicardMultiplication
