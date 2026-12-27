/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:06:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ChargeSquare
public import CatLib.FusionCategory.Grading.CrossedLift

/-! # Testing lifts on a system of homogeneous representatives

A full tensor functor meeting every isomorphism class in each homogeneous
piece suffices to test the crossing equations, including the right module
condition. Its tensorator can be arbitrary.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAut
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k G C K D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [BraidedFusionCategory k C]
    [Category* K] [MonoidalCategory K]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]

/-- Homogeneous representatives, possibly taken in a different category. -/
structure FusionGrading.SectorCover (γ : FusionGrading k D G) (d : K → G) (I : K ⥤ D) : Prop where
  mul (m n : K) : d (m ⊗ n) = d m * d n
  support (m : K) : γ.component k D (d m) (I.obj m)
  cover {g : G} {m : D} (hm : γ.component k D g m) : ∃ x, d x = g ∧ Nonempty (I.obj x ≅ m)

variable [CategoricalGroupAction G D] [TensorGroupAction k G D] {γ : FusionGrading k D G}
    {d : K → G} {I : K ⥤ D} [I.Monoidal] (c : γ.SectorCover d I)
    (B : CrossedBraiding γ) (F : C ⥤ K) [F.Monoidal] (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal]
local notation "A" a:max => Functor.obj (BraidedAut.action L) (Discrete.mk a)
local notation "M" a:max b:max => actionMul L (Discrete.mk a) (Discrete.mk b)

namespace FusionGrading.SectorCover

omit [CategoricalGroupAction G D] [TensorGroupAction k G D] [I.Monoidal] in
include c in
theorem component {g : G} {m : K} (hm : d m = g) : γ.component k D g (I.obj m) := by
  subst g
  exact c.support m

/-- Equations on the representatives before applying the comparison functor. -/
structure Crossing where
  iso {g : G} (m : K) (hm : d m = g) (X : C) : m ⊗ F.obj X ≅ F.obj ((A g).obj X) ⊗ m
  natural {g : G} {m n : K} (hm : d m = g) (hn : d n = g) (f : m ⟶ n) (X : C) :
    ChargeSquare (iso m hm X) (iso n hn X) f
  charge {g : G} {m : K} (hm : d m = g) {X Y : C} (f : X ⟶ Y) :
    m ◁ F.map f ≫ (iso m hm Y).hom = (iso m hm X).hom ≫ F.map ((A g).map f) ▷ m
  tensor {g : G} {m : K} (hm : d m = g) (X Y : C) :
    (α_ m (F.obj X) (F.obj Y)).hom ≫ m ◁ μ F X Y ≫ (iso m hm (X ⊗ Y)).hom =
      (iso m hm X).hom ▷ F.obj Y ≫ (α_ (F.obj ((A g).obj X)) m (F.obj Y)).hom ≫
        F.obj ((A g).obj X) ◁ (iso m hm Y).hom ≫
        (α_ (F.obj ((A g).obj X)) (F.obj ((A g).obj Y)) m).inv ≫ μ ((A g) ⋙ F) X Y ▷ m
  product {g h : G} {m n : K} (hm : d m = g) (hn : d n = h) (p : d (m ⊗ n) = g*h) (X : C) :
    (α_ m n (F.obj X)).inv ≫ (iso (m ⊗ n) p X).hom =
      m ◁ (iso n hn X).hom ≫ (α_ m (F.obj ((A h).obj X)) n).inv ≫
        (iso m hm ((A h).obj X)).hom ▷ n ≫ (α_ (F.obj ((A g).obj ((A h).obj X))) m n).hom ≫
          F.map ((M g h).hom.app X) ▷ (m ⊗ n)
  right {g : G} {m n : K} (hm : d m = g) (hn : d n = 1) (p : d (m ⊗ n) = g) (X : C) :
    ∃ s : n ⊗ F.obj X ≅ F.obj X ⊗ n, (ChargeSquare.map I s).hom =
      (B.neutralIso (c.component hn) (I.obj (F.obj X))).hom ∧
      (α_ m n (F.obj X)).inv ≫ (iso (m ⊗ n) p X).hom =
        m ◁ s.hom ≫ (α_ m (F.obj X) n).inv ≫ (iso m hm X).hom ▷ n ≫
          (α_ (F.obj ((A g).obj X)) m n).hom

namespace Crossing
variable {c B F L} (q : c.Crossing B F L)
local notation "V" => F ⋙ I

/-- The induced crossing, with independence of the representative below. -/
def extend {g : G} {m : D} (hm : γ.component k D g m) (X : C) :
    m ⊗ (V).obj X ≅ (V).obj ((A g).obj X) ⊗ m :=
  ChargeSquare.transport (ChargeSquare.map I (q.iso _ (c.cover hm).choose_spec.1 X))
    (c.cover hm).choose_spec.2.some

variable [I.Full]

theorem test {g : G} {m : D} {x : K} (hm : γ.component k D g m) (hx : d x = g)
    (f : I.obj x ⟶ m) (X : C) :
    ChargeSquare (ChargeSquare.map I (q.iso _ hx X)) (q.extend hm X) f := by
  let y := (c.cover hm).choose
  let e : I.obj y ≅ m := (c.cover hm).choose_spec.2.some
  obtain ⟨u,hu⟩ := I.map_surjective (f ≫ e.inv)
  have w := (ChargeSquare.map_square I (q.natural hx (c.cover hm).choose_spec.1 u X)).comp
    (ChargeSquare.square _ e)
  rw [hu,Category.assoc,Iso.inv_hom_id,Category.comp_id] at w
  exact w

theorem extend_natural {g : G} {m n : D} (hm : γ.component k D g m) (hn : γ.component k D g n)
    (f : m ⟶ n) (X : C) : ChargeSquare (q.extend hm X) (q.extend hn X) f := by
  obtain ⟨x,hx,⟨e⟩⟩ := c.cover hm
  have w := (q.test hm hx e.hom X).symm.comp (q.test hn hx (e.hom ≫ f) X)
  rwa [Iso.inv_hom_id_assoc] at w

theorem extend_charge {g : G} {m : D} (hm : γ.component k D g m) {X Y : C} (f : X ⟶ Y) :
    m ◁ (V).map f ≫ (q.extend hm Y).hom = (q.extend hm X).hom ≫ (V).map ((A g).map f) ▷ m := by
  obtain ⟨x,hx,⟨e⟩⟩ := c.cover hm
  exact (q.test hm hx e.hom X).charge (q.test hm hx e.hom Y) _ _
    (ChargeSquare.map_charge I _ _ (q.charge hx f))

theorem extend_tensor {g : G} {m : D} (hm : γ.component k D g m) (X Y : C) :
    (α_ m ((V).obj X) ((V).obj Y)).hom ≫ m ◁ μ V X Y ≫ (q.extend hm (X ⊗ Y)).hom =
      (q.extend hm X).hom ▷ (V).obj Y ≫ (α_ ((V).obj ((A g).obj X)) m ((V).obj Y)).hom ≫
        (V).obj ((A g).obj X) ◁ (q.extend hm Y).hom ≫
        (α_ ((V).obj ((A g).obj X)) ((V).obj ((A g).obj Y)) m).inv ≫ μ ((A g) ⋙ V) X Y ▷ m := by
  obtain ⟨x,hx,⟨e⟩⟩ := c.cover hm
  apply (q.test hm hx e.hom X).tensor (q.test hm hx e.hom Y) (q.test hm hx e.hom (X ⊗ Y))
  have w := ChargeSquare.map_tensor I _ _ (q.tensor hx X Y)
  rw [comp_μ (A g) F,I.map_comp] at w
  rw [comp_μ (A g) V,comp_μ F I,comp_μ F I,Category.assoc]
  exact w

theorem pair {g : G} {x y : K} (p : d (x ⊗ y) = g)
    (h : γ.component k D g (I.obj x ⊗ I.obj y)) (X : C) :
    ChargeSquare (q.extend h X) (ChargeSquare.map I (q.iso _ p X)) (μ I x y) :=
  ChargeSquare.symm (e := (μIso I x y).symm) (q.test h p (δ I x y) X)

theorem extend_product {g h : G} {m n : D} (hm : γ.component k D g m)
    (hn : γ.component k D h n) (X : C) :
    (α_ m n ((V).obj X)).inv ≫ (q.extend (γ.tensor_support hm hn) X).hom =
      m ◁ (q.extend hn X).hom ≫ (α_ m ((V).obj ((A h).obj X)) n).inv ≫
        (q.extend hm ((A h).obj X)).hom ▷ n ≫
        (α_ ((V).obj ((A g).obj ((A h).obj X))) m n).hom ≫
          (V).map ((M g h).hom.app X) ▷ (m ⊗ n) := by
  obtain ⟨x,hx,⟨e⟩⟩ := c.cover hm
  obtain ⟨y,hy,⟨f⟩⟩ := c.cover hn
  have p : d (x ⊗ y) = g*h := by rw [c.mul,hx,hy]
  have hxy := γ.tensor_support (c.component hx) (c.component hy)
  exact (q.test hn hy f.hom X).product (q.test hm hx e.hom ((A h).obj X))
    (q.extend_natural hxy _ (e.hom ⊗ₘ f.hom) X) _
    (ChargeSquare.map_product I _ (q.product hx hy p X) (q.pair p hxy X))

theorem extend_right {g : G} {m n : D} (hm : γ.component k D g m)
    (hn : γ.component k D 1 n) (w : γ.component k D g (m ⊗ n)) (X : C) :
    m ◁ (B.neutralIso hn ((V).obj X)).hom ≫ (α_ m ((V).obj X) n).inv ≫
      (q.extend hm X).hom ▷ n ≫ (α_ ((V).obj ((A g).obj X)) m n).hom =
      (α_ m n ((V).obj X)).inv ≫ (q.extend w X).hom := by
  obtain ⟨x,hx,⟨e⟩⟩ := c.cover hm
  obtain ⟨y,hy,⟨f⟩⟩ := c.cover hn
  have p : d (x ⊗ y) = g := by rw [c.mul,hx,hy,mul_one]
  have hxy : γ.component k D g (I.obj x ⊗ I.obj y) := by
    simpa only [mul_one] using γ.tensor_support (c.component hx) (c.component hy)
  obtain ⟨s,hs,t⟩ := q.right hx hy p X
  have r : ChargeSquare (ChargeSquare.map I s) (B.neutralIso hn ((V).obj X)) f.hom := by
    rw [ChargeSquare,hs]
    exact B.neutralIso_left _ _ _ _
  have u := ChargeSquare.map_product I (s := s) (a := q.iso x hx X) (𝟙 _) (by
      rw [id_whiskerRight,Category.comp_id]
      exact t) (q.pair p hxy X)
  rw [I.map_id] at u
  have z := r.product (q.test hm hx e.hom X) (q.extend_natural hxy w (e.hom ⊗ₘ f.hom) X) (𝟙 _) u
  rw [id_whiskerRight,Category.comp_id] at z
  exact z.symm

/-- Extend the lift from the representatives to all homogeneous objects. -/
def liftCrossing : B.LiftCrossing V L where
  iso h := q.extend h
  natural hm hn f X := q.extend_natural hm hn f X
  charge hm _ _ f := q.extend_charge hm f
  right hm hn p X := q.extend_right hm hn p X
  tensor hm X Y := q.extend_tensor hm X Y
  product hm hn X := q.extend_product hm hn X

end Crossing
end FusionGrading.SectorCover
end CatLib
