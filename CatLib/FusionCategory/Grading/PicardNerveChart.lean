/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:07:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNerveMultiplication
public import CatLib.CategoryTheory.Monoidal.TensorChainComparison

/-! # The homogeneous comparison over a bar simplex
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroup.NerveFrame.Section

open CategoryTheory MonoidalCategory Limits MonoidalSimplex
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M : Type*} [Category* M] [MonoidalCategory M]
    {P : BrauerPicardFrame k C M}

open Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option maxRecDepth 5200
variable {G : Type u} [Group G] (D : Discrete G ⥤ M) [D.Monoidal]
    (one : P.piece (D.obj (Discrete.mk 1)) = FiniteSemisimpleBimoduleCategory.regular k C)

variable (s : P.Section)
local notation "Q" => P.multiplication D one
local notation "T" => OrthogonalSum.Products.Comparisons.reassociation (PicardMultiplication.comparisons Q (s.reassociation D one))
local notation "incl" a:max => PicardMultiplication.tag Q a

theorem tagProduct_id (a b : G) (x : ((Q).piece a).carrier) (y : ((Q).piece b).carrier) :
    (tagProduct D one (rfl : a*b = a*b)).hom.app (x,y) =
      𝟙 ((Q).products.obj ((incl a).obj x) ((incl b).obj y)) := rfl

/-- Reassociation commutes with tagging for any labelling of a tetrahedron. -/
theorem tag_square {a b c l r t : G} (p : a*b = l) (q : l*c = t) (w : b*c = r) (z : a*r = t)
    (x : ((Q).piece a).carrier) (y : ((Q).piece b).carrier) (v : ((Q).piece c).carrier) :
    (T).right ((tagProduct D one p).hom.app (x,y)) ((incl c).obj v) ≫
        (tagProduct D one q).hom.app ((P.pairing (actionTriangle D p)).tensor.obj.toFunctor.obj (x,y),v) ≫
        (incl t).map ((s.actionFiller D p q w z).val.hom.app (x,y,v)) =
      (T).α ((incl a).obj x) ((incl b).obj y) ((incl c).obj v) ≫
        (T).left ((incl a).obj x) ((tagProduct D one w).hom.app (y,v)) ≫
        (tagProduct D one z).hom.app (x,(P.pairing (actionTriangle D w)).tensor.obj.toFunctor.obj (y,v)) := by
  subst l r; subst z
  rw [tagProduct_id, tagProduct_id, tagProduct_id]
  unfold TensorReassociation.left TensorReassociation.right
  erw [(T).map_id, (T).map_id, Category.id_comp, Category.id_comp, Category.comp_id]
  exact (s.tag_reassociate D one a b c x y v).symm

variable {n : ℕ} (x : Fin (n+1) → G)

theorem compose (i j l : Fin (n+1)) : ((x i)⁻¹*x j)*((x j)⁻¹*x l) = (x i)⁻¹*x l := by
  simp [mul_assoc]

/-- Forget the balancing on the actual interval products. -/
abbrev barChain := (s.diagram ((vertices x).map D)).chain

/-- The homogeneous comparison, with no pentagon assumption on either side. -/
def barComparison : (s.barChain D x).Comparison (TensorChain.constant (Fin (n+1)) T) where
  F {i j} _ := incl ((x i)⁻¹*x j)
  μ {i j l} _ _ X Y := (tagProduct D one (compose x i j l)).app (X,Y)
  natural {i j l} _ _ _ _ _ _ f g := by
    refine (congrArg (· ≫ _) ((Q).products.map_single f g)).trans ?_
    exact (tagProduct D one (compose x i j l)).hom.naturality (f ×ₘ g)
  assoc {i j l m} _ _ _ X Y Z := s.tag_square D one (compose x i j l) (compose x i l m)
    (compose x j l m) (compose x i j m) X Y Z

end CatLib.CategoricalGroup.NerveFrame.Section
