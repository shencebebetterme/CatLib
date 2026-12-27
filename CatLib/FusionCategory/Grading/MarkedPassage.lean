/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:35:10 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftPassage

/-!
# Changes of the twisted charge on the marked pieces

The passage uses the inverse central crossing followed by a change of
the acting charge. For a comparison of central markings the remaining
condition therefore involves only the left lineators of the pieces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite TensorReassociation
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u

section
variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [MonoidalCategory C] [MonoidalCategory D]
    {J : B ⥤ C} {K : B ⥤ D} {F : C ⥤ D} [F.Monoidal]
    {i : J ⋙ F ≅ K} {X Y : B} {m x y : C} {v w : D}
    {s : m ⊗ J.obj X ≅ J.obj Y ⊗ m} {t : F.obj m ⊗ K.obj X ≅ K.obj Y ⊗ F.obj m}

theorem PreservesPassage.iff_lineators
    (β : J.obj X ⊗ m ≅ m ⊗ J.obj X) (β' : K.obj X ⊗ F.obj m ≅ F.obj m ⊗ K.obj X)
    (l : x ≅ J.obj X ⊗ m) (r : y ≅ J.obj Y ⊗ m) (u : v ≅ K.obj X ⊗ F.obj m)
    (a : w ≅ K.obj Y ⊗ F.obj m) (p : v ≅ F.obj x) (q : w ≅ F.obj y)
    (f : x ⟶ y) (g : v ⟶ w)
    (h : μ F (J.obj X) m ≫ F.map β.hom ≫ δ F m (J.obj X) ≫ F.obj m ◁ i.hom.app X =
      i.hom.app X ▷ F.obj m ≫ β'.hom)
    (d : p.hom ≫ F.map l.hom = u.hom ≫ i.inv.app X ▷ F.obj m ≫ μ F (J.obj X) m)
    (e : q.hom ≫ F.map r.hom = a.hom ≫ i.inv.app Y ▷ F.obj m ≫ μ F (J.obj Y) m)
    (z : l.hom ≫ β.hom ≫ s.hom = f ≫ r.hom)
    (j : u.hom ≫ β'.hom ≫ t.hom = g ≫ a.hom) :
    PreservesPassage F i s t ↔ p.hom ≫ F.map f = g ≫ q.hom := by
  rw [PreservesPassage,mapPair,← cancel_epi (μ F (J.obj X) m ≫ F.map β.hom ≫ δ F m (J.obj X)),
    ← cancel_epi (u.hom ≫ i.inv.app X ▷ F.obj m),
    ← cancel_mono (i.inv.app Y ▷ F.obj m ≫ μ F (J.obj Y) m),
    ← cancel_mono (F.map r.hom)]
  simp only [Category.assoc,δ_μ_assoc,← comp_whiskerRight_assoc,i.hom_inv_id_app,
    id_whiskerRight,Category.id_comp,reassoc_of% h,i.inv_hom_id_app]
  rw [← reassoc_of% d,δ_μ,Category.comp_id,← F.map_comp β.hom s.hom,← F.map_comp l.hom,z,F.map_comp,
    reassoc_of% j,e]

end

namespace PicardMultiplication
open CompatibleReassociation
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    {P Q : PicardMultiplication k G B} {s : P.NeutralCharge} {t : Q.NeutralCharge}
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}
    {D : Discrete G ⥤ BraidedAut k B} [D.Monoidal]
    (x : s.Twist D) (y : t.Twist D)
local notation "A" g:max => Functor.obj (BraidedAut.action D) (Discrete.mk g)

def ProductIso.PreservesTwist (j : P.ProductIso Q) : Prop :=
  ∀ g T m, μₗ (j.F g) T m ≫ (j.F g).map ((x.charge g).iso T m).hom =
    ((y.charge g).iso T ((j.F g).obj m)).hom ≫ μₗ (j.F g) ((A g).obj T) m

namespace MarkedMap
variable (p : MarkedMap a b)
local notation "V" => p.j.piecesComparison p.w
local notation "L" => p.total

theorem passage_iff (h : PreservesHalfBraiding p.total p.e.symm (a.half s) (b.half t))
    (g : G) (T : B) (m : (P.piece g).carrier) :
    let n : a.pieces := (P.tag g).obj m
    PreservesPassage (L) p.e.symm (a.pass x n T) (b.pass y ((L).obj n) T) ↔
      (p.l g T m).hom ≫ (p.F g).map ((x.charge g).iso T m).hom =
        ((y.charge g).iso T ((p.F g).obj m)).hom ≫ (p.l g ((A g).obj T) m).hom := by
  intro n
  let U := (A g).obj T
  let u := (inside x a.property.1 a.identityCorrection n T).hom
  let v := (inside y b.property.1 b.identityCorrection ((L).obj n) T).hom
  have z := PreservesPassage.iff_lineators (i := p.e.symm)
    ((a.half s T).β n) ((b.half t T).β ((L).obj n)) (a.left T n) (a.left U n)
    (b.left T ((L).obj n)) (b.left U ((L).obj n)) (p.s T n) (p.s U n) u v (h T n)
    ((a.unitMove T).changeLeft_eq (b.unitMove T) (a.unitMark T) (b.unitMark T) (L) (p.e.app T) n)
    ((a.unitMove U).changeLeft_eq (b.unitMove U) (a.unitMark U) (b.unitMark U) (L) (p.e.app U) n)
    (a.left_pass x n T) (b.left_pass y ((L).obj n) T)
  refine z.trans ?_
  rw [← (Q.tag g).map_injective.eq_iff,Functor.map_comp,Functor.map_comp,p.tag_l,p.tag_l,p.tag_F]
  rfl

theorem lift_iff (h : PreservesHalfBraiding p.total p.e.symm (a.half s) (b.half t)) :
    (V).PreservesLift p.e.symm (a.passages x) (b.passages y) ↔ p.productIso.PreservesTwist x y := by
  constructor
  · intro w g T m
    exact (p.passage_iff x y h g T m).mp (w (m := (P.tag g).obj m) rfl T)
  · rintro w g ⟨l,m⟩ hl T
    change l = g at hl
    subst l
    exact (p.passage_iff x y h g T m).mpr (w g T m)

end MarkedMap

theorem ProductIso.preservesTwist_iff (j : P.ProductIso Q) (w : j.Intertwines a.val b.val)
    (h : j.PreservesCharge s t) :
    j.PreservesTwist x y ↔ (j.toProductMap.piecesComparison w).PreservesLift
      (j.markingIso w).symm (a.passages x) (b.passages y) := by
  refine Iff.trans ?_ ((j.marked w).lift_iff x y ((j.preservesCharge_iff s t w).mp h)).symm
  change _ ↔ ∀ g T m, ((j.marked w).l g T m).hom ≫ (j.F g).map ((x.charge g).iso T m).hom =
    ((y.charge g).iso T ((j.F g).obj m)).hom ≫ ((j.marked w).l g ((A g).obj T) m).hom
  simp only [j.marked_left,ProductIso.PreservesTwist]

end PicardMultiplication
end CatLib
