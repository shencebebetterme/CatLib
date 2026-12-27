/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:17:53 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentLineators

/-! # The three product squares of a marked map -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.MarkedMap
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.LaxLeftLinear TensorReassociation
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B}
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}
    (p : MarkedMap a b)
local notation "J" => total p

variable (g h : G) (T : B) (m : (P.piece g).carrier) (n : (P.piece h).carrier)

theorem tag_app :
    (Q.tag (g*h)).map ((p.j.i g h).inv.app (m,n)) =
      μ (J) ((P.tag g).obj m) ((P.tag h).obj n) := rfl

theorem left :
    ((Q.product g h).outer.leftIso T ((p.F g).obj m) ((p.F h).obj n)).hom ≫
        ((Q.product g h).tensor.obj.first ((p.F h).obj n)).map (p.l g T m).hom ≫
          (p.j.i g h).inv.app (T ⊙ₗ m,n) =
      T ⊴ₗ (p.j.i g h).inv.app (m,n) ≫
        (p.l (g*h) T ((P.product g h).tensor.obj.toFunctor.obj (m,n))).hom ≫
          (p.F (g*h)).map ((P.product g h).outer.leftIso T m n).hom := by
  apply (Q.tag (g*h)).map_injective
  simp only [Functor.map_comp,← Q.translateLeft_tag,p.tag_l,p.tag_F,p.tag_app]
  rw [← Q.tag_right b.val,p.tag_l]
  exact ((a.unitMove T).changeLeft_tensor (b.unitMove T) (a.unitMark T) (b.unitMark T)
    (J) (p.e.app T) ((P.tag g).obj m) ((P.tag h).obj n)).symm

theorem balance :
    ((Q.product g h).tensor.obj.first ((p.F h).obj n)).map (p.r g m T).hom ≫
        (p.j.i g h).inv.app (m ⊙ᵣ T,n) ≫
          (p.F (g*h)).map ((P.product g h).tensor.obj.balance m T n).hom =
      ((Q.product g h).tensor.obj.balance ((p.F g).obj m) T ((p.F h).obj n)).hom ≫
        ((Q.product g h).tensor.obj.second ((p.F g).obj m)).map (p.l h T n).hom ≫
          (p.j.i g h).inv.app (m,T ⊙ₗ n) := by
  apply (Q.tag (g*h)).map_injective
  simp only [Functor.map_comp,p.tag_F,p.tag_app]
  rw [← Q.tag_right b.val,← Q.tag_left b.val,p.tag_l,p.tag_r]
  exact ((a.unitMove T).change_balance (b.unitMove T) (a.unitMark T) (b.unitMark T)
    (J) (p.e.app T) ((P.tag g).obj m) ((P.tag h).obj n)).symm

theorem right :
    ((Q.product g h).outer.rightIso ((p.F g).obj m) ((p.F h).obj n) T).hom ≫
        ((Q.product g h).tensor.obj.second ((p.F g).obj m)).map (p.r h n T).hom ≫
          (p.j.i g h).inv.app (m,n ⊙ᵣ T) =
      (p.j.i g h).inv.app (m,n) ⊵ᵣ T ≫
        (p.r (g*h) ((P.product g h).tensor.obj.toFunctor.obj (m,n)) T).hom ≫
          (p.F (g*h)).map ((P.product g h).outer.rightIso m n T).hom := by
  let d := (Q.product g h).outer.rightIso ((p.F g).obj m) ((p.F h).obj n) T
  let e := (P.product g h).outer.rightIso m n T
  apply (cancel_epi d.inv).mp
  apply (cancel_mono ((p.F (g*h)).map e.inv)).mp
  erw [d.inv_hom_id_assoc,Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    ← (p.F (g*h)).map_comp,e.hom_inv_id,(p.F (g*h)).map_id,Category.comp_id]
  apply (Q.tag (g*h)).map_injective
  simp only [Functor.map_comp,← Q.translateRight_tag,p.tag_r,p.tag_F,p.tag_app]
  rw [← Q.tag_left b.val,p.tag_r]
  exact ((a.unitMove T).changeRight_tensor (b.unitMove T) (a.unitMark T) (b.unitMark T)
    (J) (p.e.app T) ((P.tag g).obj m) ((P.tag h).obj n)).symm

end CatLib.PicardMultiplication.MarkedMap
