/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:55:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedExtension
public import CatLib.FusionCategory.Grading.PicardCentralTranslation
public import CatLib.FusionCategory.Grading.ProductCriterion
public import CatLib.FusionCategory.Grading.CentralSquare
public import CatLib.TensorCategory.Extension.TranslationHalfBraiding

/-! # The central marking induced by a neutral charge -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory MonoidalOpposite TensorReassociation
open Functor.LaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B}
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}
    (s : P.NeutralCharge) (t : Q.NeutralCharge)

namespace CoherentReassociation
variable (a)

/-- The charge on all sectors as a half-braiding of the neutral marking. -/
def half (T : B) : HalfBraiding (a.marking.obj T) :=
  (a.unitMove T).half (a.unitMark T) (s.interchange T)
    (a.property.1.swap_contracts a.identityCorrection s T)

@[reassoc] theorem left_half (T : B) (x : a.pieces) :
    (a.left T x).hom ≫ ((a.half s T).β x).hom = (s.interchange T).hom.app x ≫ (a.right x T).hom :=
  (a.left T x).hom_inv_id_assoc _

end CoherentReassociation

namespace MarkedMap
variable (p : MarkedMap a b)

/-- The central square on the homogeneous category records exactly the
compatibility of the lifted component lineators with the two charges. -/
theorem central_iff :
    PreservesHalfBraiding p.total p.e.symm (a.half s) (b.half t) ↔
      p.productIso.PreservesCharge s t := by
  have e (g : G) (T : B) (m : (P.piece g).carrier) :
      (p.s T ((P.tag g).obj m)).hom ≫ p.total.map ((s.interchange T).hom.app ((P.tag g).obj m)) =
          (t.interchange T).hom.app (p.total.obj ((P.tag g).obj m)) ≫ (p.t T ((P.tag g).obj m)).hom ↔
        (p.l g T m).hom ≫ (p.F g).map (s.iso g T m).hom =
          (t.iso g T ((p.F g).obj m)).hom ≫ (p.r g m T).hom := by
    rw [← (Q.tag g).map_injective.eq_iff,Functor.map_comp,Functor.map_comp,p.tag_l,p.tag_r,p.tag_F]
    rfl
  have h (T : B) (x : a.pieces) := (a.unitMove T).half_change_iff (b.unitMove T)
    (a.unitMark T) (b.unitMark T) (s.interchange T) (t.interchange T)
    (a.property.1.swap_contracts a.identityCorrection s T)
    (b.property.1.swap_contracts b.identityCorrection t T) p.total (p.e.app T) x
  constructor
  · intro w g T m
    exact (e g T m).mp ((h T _).mp (w T _))
  · rintro w T ⟨g,m⟩
    exact (h T _).mpr ((e g T m).mpr (w g T m))

end MarkedMap

namespace ProductIso
variable (j : P.ProductIso Q) (w : j.Intertwines a.val b.val)

/-- The canonical comparison is marked using the left lineator at the unit. -/
def marked : MarkedMap a b where
  j := j.toProductMap
  w := w
  e := j.markingIso w
  monoidal := j.markingIso_monoidal w

theorem marked_left (g : G) (T : B) (m : (P.piece g).carrier) :
    ((j.marked w).l g T m).hom = μₗ (j.F g) T m := by
  apply (Q.tag g).map_injective
  rw [(j.marked w).tag_l]
  let p := j.marked w
  let x := (P.tag g).obj m
  apply (cancel_mono (p.total.map (a.left T x).hom)).mp
  exact ((a.unitMove T).changeLeft_eq (b.unitMove T) (a.unitMark T) (b.unitMark T)
    p.total (p.e.app T) x).trans (j.unitIso_action_μ w T x)

omit [IsAlgClosed k] in
theorem balance_inv (g h : G) (T : B) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    ((Q.product g h).tensor.obj.first ((j.F h).obj n)).map (μₗ (j.F g) (mop T) m) ≫
        (j.toProductMap.i g h).inv.app (m ⊙ᵣ T,n) ≫
          (j.F (g*h)).map ((P.product g h).tensor.obj.balance m T n).hom =
      ((Q.product g h).tensor.obj.balance ((j.F g).obj m) T ((j.F h).obj n)).hom ≫
        ((Q.product g h).tensor.obj.second ((j.F g).obj m)).map (μₗ (j.F h) T n) ≫
          (j.toProductMap.i g h).inv.app (m,T ⊙ₗ n) := by
  let L := (Q.product g h).tensor.obj
  have z : L.contract T (δₗ (j.F g) (mop T) m) (μₗ (j.F h) T n) ≫
        (j.toProductMap.i g h).inv.app (m,T ⊙ₗ n) =
      (j.toProductMap.i g h).inv.app (m ⊙ᵣ T,n) ≫
        (j.F (g*h)).map ((P.product g h).tensor.obj.balance m T n).hom :=
    (j.i g h).inv.comm m T n
  rw [← z,L.contract_eq,Category.assoc,Category.assoc,← Functor.map_comp_assoc,
    μₗ_comp_δₗ,CategoryTheory.Functor.map_id,Category.id_comp]

/-- The right lineator is determined by balance with a faithful neutral slice. -/
theorem marked_right (g : G) (T : B) (m : (P.piece g).carrier) :
    ((j.marked w).r g m T).hom = μₗ (j.F g) (mop T) m := by
  obtain ⟨n,h⟩ := (j.marked w).faithfulSlice g
  let L := (Q.product g 1).tensor.obj.first ((j.F 1).obj n)
  let : L.Faithful := h
  apply L.map_injective
  apply (cancel_mono ((j.toProductMap.i g 1).inv.app (m ⊙ᵣ T,n) ≫
    (j.F (g*1)).map ((P.product g 1).tensor.obj.balance m T n).hom)).mp
  have r := (j.marked w).balance g 1 T m n
  rw [j.marked_left] at r
  exact r.trans (j.balance_inv g 1 T m n).symm

theorem preservesCharge_iff :
    j.PreservesCharge s t ↔
      PreservesHalfBraiding (j.marked w).total (j.markingIso w).symm (a.half s) (b.half t) := by
  refine Iff.trans ?_ ((j.marked w).central_iff s t).symm
  change _ ↔ ∀ g T m, ((j.marked w).l g T m).hom ≫ (j.F g).map (s.iso g T m).hom =
    (t.iso g T ((j.F g).obj m)).hom ≫ ((j.marked w).r g m T).hom
  simp only [j.marked_left,j.marked_right,PreservesCharge]

end ProductIso
end CatLib.PicardMultiplication
