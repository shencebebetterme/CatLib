/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:34:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardComponentTranslation
public import CatLib.CategoryTheory.Monoidal.UnitComparison

/-! # The categorical Picard action of a charged multiplication

A balanced reassociation of the original products is enough to obtain
the monoidal functor axiom. Faithful central transport detects it, and
the neutral component supplies the unit comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PicardModule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe u

namespace FusionCenter.CoherentTransport
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [BraidedFusionCategory k C] [MonoidalCategory B]
    {T : B ⥤ Center C ⥤ Center C} [∀ X, (T.obj X).Monoidal] [T.Faithful]
    (S : CoherentTransport T) {M N P L R X : B}

/-- With faithful transport the square on central objects also detects associativity. -/
theorem square_of_mul_assoc
    (a : M ⊗ N ⟶ L) (b : L ⊗ P ⟶ X) (c : N ⊗ P ⟶ R) (d : M ⊗ R ⟶ X)
    (e : ∀ Z, (T.obj P).map ((S.mul M N).hom.app Z ≫ (T.map a).app Z) ≫
      (S.mul L P).hom.app Z ≫ (T.map b).app Z =
      ((S.mul N P).hom.app ((T.obj M).obj Z) ≫ (T.map c).app ((T.obj M).obj Z)) ≫
        (S.mul M R).hom.app Z ≫ (T.map d).app Z) :
    a ▷ P ≫ b = (α_ M N P).hom ≫ M ◁ c ≫ d := by
  let t := a ▷ P ≫ b
  let t' := (α_ M N P).hom ≫ M ◁ c ≫ d
  let p := (α_ M N P).inv ≫ t
  have w : t = (α_ M N P).hom ≫ M ◁ 𝟙 (N ⊗ P) ≫ p := by
    rw [whiskerLeft_id,Category.id_comp]
    exact (Iso.hom_inv_id_assoc _ _).symm
  apply T.map_injective
  apply NatTrans.ext
  funext Z
  have r := (S.mul_assoc_of_square (𝟙 _) t (𝟙 _) p
    (by rw [id_whiskerRight,Category.id_comp]; exact w) Z).trans
    (((S.mul_assoc_of_square a b (𝟙 _) p w Z).symm.trans (e Z)).trans
      (S.mul_assoc_of_square (𝟙 _) t' c d (by rw [id_whiskerRight,Category.id_comp]) Z).symm)
  rw [CategoryTheory.Functor.map_id,NatTrans.id_app,Category.comp_id,cancel_epi,cancel_epi] at r
  exact r

end FusionCenter.CoherentTransport

namespace PicardMultiplication.NeutralCharge.Positive
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {b : P.NeutralCharge} (hb : b.Positive)
    (nd : IsMugerNondegenerate C)

local notation "S" a:max => picard b hb a
local notation "p" g:max h:max => multiply hb g h nd

/-- The family of recovered Picard modules. -/
def action : Discrete G ⥤ PicardModule k C := Discrete.functor (picard b hb)

/-- Central realization with an arbitrary identification of the product degree. -/
theorem realizesTo {g h t : G} (i : g*h = t) :
    letI := monoidal k C nd
    (P.productTo i).Realizes (hb.comparison g) (hb.comparison h) (hb.comparison t)
      ((coherentTransport.{u,u+1} nd).mul (S g) (S h) ≪≫
        (transportFunctor.{u,u+1} k C).mapIso (asIso (p g h ≫ hb.action.map (Discrete.eqToHom' i)))) := by
  let := monoidal k C nd
  subst t
  have w : asIso (p g h ≫ hb.action.map (Discrete.eqToHom' (rfl : g*h = g*h))) =
      asIso (p g h) := by
    apply Iso.ext
    exact (congrArg (p g h ≫ ·) (hb.action.map_id (Discrete.mk (g*h)))).trans (Category.comp_id _)
  rw [w]
  exact hb.realizes g h nd

variable {a : P.Reassociation} (ha : P.CompatibleReassociation a)
include ha in
/-- Reassociation on the sector products forces the functor associativity axiom. -/
theorem associative (g h l : G) :
    letI := monoidal k C nd
    (p g h) ▷ (S l) ≫ p (g*h) l ≫ hb.action.map (Discrete.eqToHom' (mul_assoc g h l)) =
      (α_ (S g) (S h) (S l)).hom ≫ (S g) ◁ (p h l) ≫ p g (h*l) := by
  let := monoidal k C nd
  let := transportFunctor_faithful.{u,u+1} nd
  apply (coherentTransport.{u,u+1} nd).square_of_mul_assoc
  exact ((hb.realizes g h nd).reassociation_iff (hb.realizesTo nd (mul_assoc g h l))
    (hb.realizes h l nd) (hb.realizes g (h*l) nd) (P.hasInverse (g*(h*l)))).mp
      ⟨a g h l, ha g h l⟩

include nd in
theorem unit : Nonempty (regularRepresentative k C ⟶ S (1 : G)) := by
  have w : ((S 1).product (S 1)).cls = (S ((1 : G)*1)).cls :=
    (nonempty_hom_iff _ _).mp ⟨p 1 1⟩
  rw [product_class,one_mul] at w
  apply (nonempty_hom_iff _ _).mpr
  change (regularRepresentative k C).cls = _
  rw [regularRepresentative_class]
  exact mul_left_cancel ((mul_one _).trans w.symm)

/-- The unique unit correction preserves the multiplication just obtained. -/
@[instance_reducible] def actionMonoidal (ha : P.CompatibleReassociation a) :
    letI := monoidal k C nd
    hb.action.Monoidal := by
  letI := monoidal k C nd
  refine (coreMonoidalOfAssociativity hb.action (asIso (hb.unit nd).some)
    (fun X Y => asIso (p X.as Y.as)) ?_ ?_).toMonoidal
  · intro X Y X' Y' f d
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    obtain rfl := Discrete.ext (Discrete.eq_of_hom d)
    have i := Subsingleton.elim f (𝟙 _)
    have j := Subsingleton.elim d (𝟙 _)
    rw [i,j,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,id_tensorHom_id,id_tensorHom_id,CategoryTheory.Functor.map_id,
      Category.id_comp,Category.comp_id]
  · intro X Y Z
    exact hb.associative nd ha X.as Y.as Z.as

end PicardMultiplication.NeutralCharge.Positive
end CatLib
