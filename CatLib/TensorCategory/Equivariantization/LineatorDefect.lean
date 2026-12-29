/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:17:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorDefectComposition
public import CatLib.TensorCategory.Equivariantization.MonoidalFunctor

/-! # The two sides of the lineator multiplication square

For a natural comparison of tensor actions, compare crossing a product
in one step to crossing each factor in turn. For arbitrary comparisons
the tensor defects on the second path multiply, with the first input
translated by the second group element.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction.Lineator
open CategoryTheory MonoidalCategory Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    {F : C ⥤ D} (u : ∀ g : G, F ⋙ act D g ≅ act C g ⋙ F)

def direct (g h : G) : (F ⋙ act D h) ⋙ act D g ≅ act C (g*h) ⋙ F :=
  Functor.associator F (act D h) (act D g) ≪≫
    isoWhiskerLeft F (mulIso D g h) ≪≫ u (g*h)

def successive (g h : G) : (F ⋙ act D h) ⋙ act D g ≅ act C (g*h) ⋙ F :=
  isoWhiskerRight (u h) (act D g) ≪≫
    Functor.associator (act C h) F (act D g) ≪≫
    isoWhiskerLeft (act C h) (u g) ≪≫
    (Functor.associator (act C h) (act C g) F).symm ≪≫
    isoWhiskerRight (mulIso C g h) F

theorem direct_app (g h : G) (X : C) :
    (direct u g h).hom.app X = (mulIso D g h).hom.app (F.obj X) ≫ (u (g*h)).hom.app X := by
  simp [direct]

theorem successive_app (g h : G) (X : C) :
    (successive u g h).hom.app X = (act D g).map ((u h).hom.app X) ≫
      (u g).hom.app ((act C h).obj X) ≫ F.map ((mulIso C g h).hom.app X) := by
  simp [successive]

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalGroupAction G C]
    [MonoidalGroupAction G D] [F.Monoidal]

theorem direct_monoidal (g h : G) [(u (g*h)).hom.IsMonoidal] :
    (direct u g h).hom.IsMonoidal :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator F (act D h) (act D g)).hom ≫
    whiskerLeft F (mulIso D g h).hom ≫ (u (g*h)).hom))

theorem successive_monoidal (g h : G) [(u g).hom.IsMonoidal] [(u h).hom.IsMonoidal] :
    (successive u g h).hom.IsMonoidal :=
  inferInstanceAs (NatTrans.IsMonoidal
    (whiskerRight (u h).hom (act D g) ≫ (Functor.associator (act C h) F (act D g)).hom ≫
      whiskerLeft (act C h) (u g).hom ≫ (Functor.associator (act C h) (act C g) F).inv ≫
      whiskerRight (mulIso C g h).hom F))

variable {k : Type*} [Field k] [Preadditive D] [Linear k D]
    {X Y : C} {a b : kˣ}

theorem direct_tensor (g h : G) (t : TensorDefect (u (g*h)) X Y a) :
    TensorDefect (direct u g h) X Y a := by
  have s := TensorDefect.one (k := k) (Functor.associator F (act D h) (act D g)) X Y
  have p := TensorDefect.one (k := k) (mulIso D g h) (F.obj X) (F.obj Y)
  simpa only [one_mul,direct] using s.trans ((p.whiskerLeft F).trans t)

theorem successive_tensor (g h : G) [(act D g).Linear k] (s : TensorDefect (u h) X Y a)
    (t : TensorDefect (u g) ((act C h).obj X) ((act C h).obj Y) b) :
    TensorDefect (successive u g h) X Y (a*b) := by
  have p := TensorDefect.one (k := k) (Functor.associator (act C h) F (act D g)) X Y
  let : (Functor.associator (act C h) (act C g) F).symm.hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.associator (act C h) (act C g) F).inv)
  let : (isoWhiskerRight (mulIso C g h) F).hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (whiskerRight (mulIso C g h).hom F))
  have q := TensorDefect.one (k := k) (Functor.associator (act C h) (act C g) F).symm X Y
  have r := TensorDefect.one (k := k) (isoWhiskerRight (mulIso C g h) F) X Y
  simpa only [mul_one,one_mul,successive] using (s.whiskerRight (act D g)).trans (p.trans
    ((t.whiskerLeft (act C h)).trans (q.trans r)))

end CatLib.CategoricalGroupAction.Lineator
