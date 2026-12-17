/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:55:21 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Basic

/-! # Whiskering associator vectors around the 4-simplex

Each side of the pentagon is a functor between hom categories with
endpoint identifications. The `0124` side includes the interchanger
of the two disjoint contractions `012` and `234`. We retain this
2-isomorphism even though all the other endpoint identifications are
strict, as required in Douglas–Reutter, Definition 3.3.8 and Figure 1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
universe w v u

/-- A functor with specified endpoints `F.obj x ≅ p` and `F.obj y ≅ q`. -/
structure Arc {C D : Type*} [Category* C] [Category* D] (x y : C) (p q : D) where
  F : C ⥤ D
  src : F.obj x ≅ p
  tgt : F.obj y ≅ q

namespace Arc
variable {C D : Type*} [Category* C] [Category* D] {x y : C} {p q : D}
    (a : Arc x y p q)

/-- Traverse an arc using the opposite face orientation. -/
def rev : Arc y x q p := ⟨a.F, a.tgt, a.src⟩

/-- Apply the functor, precompose by the source identification and
postcompose by the target identification. -/
def map (f : x ⟶ y) : p ⟶ q := (a.src.inv ≫ a.F.map f) ≫ a.tgt.hom

/-- With invertible input the two orientations are inverse. -/
def mapIso (f : x ≅ y) : p ≅ q where
  hom := a.map f.hom
  inv := a.rev.map f.inv
  hom_inv_id := by simp [rev, map, ← Functor.map_comp_assoc]
  inv_hom_id := by simp [rev, map, ← Functor.map_comp_assoc]

variable (k : Type*) [Field k] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- Transport of 2-cells on an arc is linear in the face vector. -/
def linear (h : a.F.Linear k) [a.F.Additive] : (x ⟶ y) →ₗ[k] (p ⟶ q) :=
  (Linear.homCongr k a.src a.tgt).toLinearMap.comp (a.F.mapLinearMap k)

/-- Linear transport with endpoints interchanged. -/
def linearRev (h : a.F.Linear k) [a.F.Additive] : (y ⟶ x) →ₗ[k] (q ⟶ p) :=
  (Linear.homCongr k a.tgt a.src).toLinearMap.comp (a.F.mapLinearMap k)

end Arc

namespace Simplex
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    (s : Simplex G)

/-- Transport along face `0123` tensors on the right by edge `34`. -/
@[instance_reducible] def a0123 : Arc s.q0123.left s.q0123.right s.start s.second where
  F := (rightTensor G s.e34).mapFunctor s.q0123.input s.e03 ⋙ postcomp _ s.t034
  src := eqToIso (by
    change G.R (G.R s.t012 s.e23 ≫ s.t023) s.e34 ≫ s.t034 = _
    rw [G.R_comp, Category.assoc])
  tgt := eqToIso (by
    change G.R ((G.α s.e01 s.e12 s.e23 ≫ G.L s.e01 s.t123) ≫ s.t013) s.e34 ≫ s.t034 = _
    rw [G.R_comp, Category.assoc])

/-- Face `0134` follows contraction of the middle pair. -/
@[instance_reducible] def a0134 : Arc s.q0134.left s.q0134.right s.second s.third :=
  ⟨precomp _ s.middle, Iso.refl _, Iso.refl _⟩

theorem middle_last :
    s.middle ≫ s.q0134.right = (s.shift ≫ G.L s.e01 s.q1234.left) ≫ s.t014 := by
  change s.middle ≫ (G.α s.e01 s.e13 s.e34 ≫ G.L s.e01 s.t134) ≫ s.t014 =
    (s.shift ≫ G.L s.e01 (G.R s.t123 s.e34 ≫ s.t134)) ≫ s.t014
  unfold middle shift
  rw [G.R_comp, G.L_comp, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (G.R (G.L s.e01 s.t123) s.e34), G.RL]
  simp only [Category.assoc]

theorem final_last :
    s.last ≫ s.q0124.right = (s.shift ≫ G.L s.e01 s.q1234.right) ≫ s.t014 := by
  change s.last ≫ (G.α s.e01 s.e12 s.e24 ≫ G.L s.e01 s.t124) ≫ s.t014 =
    (s.shift ≫ G.L s.e01 ((G.α s.e12 s.e23 s.e34 ≫ G.L s.e12 s.t234) ≫ s.t124)) ≫ s.t014
  unfold last shift
  rw [Category.assoc, ← Category.assoc (G.L _ _), ← Category.assoc (G.L _ _),
    G.LL, G.L_comp, G.L_comp]
  simp only [MonoidStructure.α, G.R_eq, G.L_eq, Category.assoc, eqToHom_trans_assoc]

/-- Transport along face `1234` tensors on the left by edge `01`. -/
@[instance_reducible] def a1234 : Arc s.q1234.left s.q1234.right s.third s.fourth where
  F := (leftTensor G s.e01).mapFunctor s.q1234.input s.e14 ⋙
    precomp _ s.shift ⋙ postcomp _ s.t014
  src := eqToIso s.middle_last.symm
  tgt := eqToIso s.final_last.symm

/-- The two ways to contract the two disjoint pairs of slots. -/
def exchange : s.first ≫ s.q0234.right ≅ s.last ≫ s.q0124.left := by
  let e : s.first ≫ (G.α s.e02 s.e23 s.e34 ≫ G.L s.e02 s.t234) ≅
      s.last ≫ G.R s.t012 s.e24 :=
    pre (G.α (G.obj s.e01 s.e12) s.e23 s.e34) (G.interchanger s.t012 s.t234) (by
      unfold first
      rw [← Category.assoc, G.RR, Category.assoc]) (by
      unfold last
      rw [Category.assoc])
  exact post e s.t024 (Category.assoc ..).symm (Category.assoc ..).symm

/-- Face `0124` starts with the disjoint interchange. -/
@[instance_reducible] def a0124 : Arc s.q0124.left s.q0124.right s.fifth s.fourth :=
  ⟨precomp _ s.last, s.exchange.symm, Iso.refl _⟩

/-- Face `0234` follows contraction of the first pair. -/
@[instance_reducible] def a0234 : Arc s.q0234.left s.q0234.right s.start s.fifth :=
  ⟨precomp _ s.first, Iso.refl _, Iso.refl _⟩

end Simplex
end CatLib.TwoCategory.StateSum.TenJ
