/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:46:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LineGeneratorCrossing

/-! # Recovering the generator squares from the two hexagons -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

open RelativeHalfBraiding CrossingSquare
local notation "H" => γ.Homogeneous
variable (r : P.Central)
local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)
open Category
set_option backward.isDefEq.respectTransparency false

open FactorTrees
variable [IsMulCommutative G]

namespace CenterTables
variable {P r} (s : P.CenterTables r) {g h l m n o a : G}

theorem leftTree_swap (p : g*h = m) (p' : h*g = m) (e : m*l = a) :
    (P.leftTree p e).hom ≫ (s.pair g h).hom ▷ P.X l =
      (s.exchange g h).hom.f.hom ▷ (P.factor m l).obj ▷ P.X a ≫
        (P.leftTree p' e).hom :=
  left_swap _ _ _ _ _ (s.pair_spec p p')

theorem rightTree_swap (q : h*l = n) (q' : l*h = n) (f : g*n = a) :
    (P.rightTree r q f).hom ≫ P.X g ◁ (s.pair h l).hom =
      (s.exchange h l).hom.f.hom ▷ (P.factor g n).obj ▷ P.X a ≫
        (P.rightTree r q' f).hom := by
  apply right_swap _ _ _ _ _ _ _ (s.pair_spec q q')
  exact ((r g).naturality_inv (s.exchange h l).hom.f).symm

omit [IsMulCommutative G] in
theorem upper_component (g : G) (V : D) :
    ((r g).β V).inv ≫ (((r g).twist (s.upper g)).β V).hom =
      ((s.upper g).app V).hom ▷ P.X g := by
  rw [← twist_hom,Iso.inv_hom_id_assoc]
  rfl

omit [IsMulCommutative G] in
theorem lower_component (g : G) (V : D) :
    (((r g).twist (s.lower g)).β V).inv =
      (((s.lower g)⁻¹).app V).hom ▷ P.X g ≫ ((r g).β V).inv := by
  have e : (r g).β V ≪≫ whiskerRightIso ((I).mapIso ((s.lower g).val.asIso.app V)) (P.X g) =
      ((r g).twist (s.lower g)).β V := Iso.ext ((r g).twist_hom (s.lower g) V)
  exact congrArg Iso.inv e.symm

theorem left_product (hex : LeftHexagon P r s) (p : g*h = m) (q : h*l = n) (q' : l*h = n)
    (w : g*l = o) (w' : l*g = o) (e : m*l = a) (e' : l*m = a) (f : g*n = a) (d : o*h = a) :
    (P.pairAt p).hom ▷ P.X l ≫ (crossProduct (s.pair g l) (s.pair h l)).hom =
      (crossProduct (((r l).twist (s.lower l)).β (P.factor g h)).symm (s.pair m l)).hom ≫
        P.X l ◁ (P.pairAt p).hom := by
  apply (left_block_iff (P.pairAt p) (P.pairAt e) (P.pairAt e')
    ((r l).β (P.factor g h)).symm _ _ (((r l).twist (s.lower l)).β (P.factor g h)).symm
    (s.pair m l) _ (s.pair_spec e e') (s.lower_component l (P.factor g h))).mp
  exact ascend (P.leftTree p e) (P.rightTree r q f) (P.rightTree r q' f)
    (P.leftTree w d) (P.leftTree w' d) (P.rightTree r p e')
    (congrArg (fun x => x.hom) (hex p q q' w w' e e' f d))
    (P.centralOmega_inv r p q e f) (s.rightTree_swap q q' f)
    (P.centralOmega_spec r w q' d f) (s.leftTree_swap w w' d)
    (P.centralOmega_inv r w' p d e')

theorem right_product (hex : RightHexagon P r s) (p : g*h = m) (p' : h*g = m) (q : h*l = n)
    (w : g*l = o) (w' : l*g = o) (e : m*l = a) (f : g*n = a) (f' : n*g = a) (d : h*o = a) :
    CrossingSquare (crossTests (((r g).twist (s.upper g)).β (P.factor h l)) (s.pair g n))
      (crossTests (s.pair g h) (s.pair g l)) (P.pairAt q).hom := by
  apply (right_block_iff (P.pairAt q) (P.pairAt f) (P.pairAt f')
    ((r g).β (P.factor h l)).symm _ _ (((r g).twist (s.upper g)).β (P.factor h l))
    (s.pair g n) _ (s.pair_spec f f') (s.upper_component g (P.factor h l))).mp
  exact ascend (P.rightTree r q f) (P.leftTree p e) (P.leftTree p' e)
    (P.rightTree r w d) (P.rightTree r w' d) (P.leftTree q f')
    (congrArg (fun x => x.hom) (hex p p' q w w' e f f' d))
    (P.centralOmega_spec r p q e f) (s.leftTree_swap p p' e)
    (P.centralOmega_inv r p' w e d) (s.rightTree_swap w w' d)
    (P.centralOmega_spec r q w' f' d)

omit [IsMulCommutative G] in
theorem pair_rfl (g h : G) : P.pairAt (rfl : g*h = g*h) = P.factorIso g h := by
  apply Iso.ext
  simp [pairAt]

def upperGenerator (hex : RightHexagon P r s) (g : G) : P.GeneratorCrossing (P.X g) :=
  P.lineGenerator r g (s.upper g) (s.liftPair g) fun h l => by
    have d := s.right_product hex (rfl : g*h = g*h) (mul_comm' h g) (rfl : h*l = h*l)
      (rfl : g*l = g*l) (mul_comm' l g) rfl (mul_assoc g h l).symm
      ((mul_comm' (h*l) g).trans (mul_assoc g h l).symm)
      (by rw [← mul_assoc,mul_comm' h g])
    rw [pair_rfl] at d
    exact d

def lowerGenerator (hex : LeftHexagon P r s) (l : G) : P.GeneratorCrossing (P.X l) :=
  P.lineGenerator r l (s.lower l) (fun g => (s.liftPair g l).symm) fun g h => by
    have d := s.left_product hex (rfl : g*h = g*h) (rfl : h*l = h*l) (mul_comm' l h)
      (rfl : g*l = g*l) (mul_comm' l g) rfl (mul_comm' l (g*h)) (mul_assoc g h l).symm
      (by rw [mul_assoc,mul_comm' l h,← mul_assoc])
    rw [pair_rfl] at d
    have e := CrossingSquare.inverse d
    rw [← inverse_product,← inverse_product] at e
    exact e

end CenterTables
end Frame

end CatLib.FusionGrading
