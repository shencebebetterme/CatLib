/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:33:29 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralLineSwap

/-! # Block crossings and their two monoidal automorphisms -/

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

variable (r : P.Central)

open FactorTrees
local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)
variable {g h l m n a : G}
set_option backward.isDefEq.respectTransparency false

variable [IsMulCommutative G] (b : BraidedCategory C)

theorem upper_component (g : G) (V : D) :
    ((r g).β V).inv ≫ (β_ (P.X g) V.obj).hom =
      ((P.decodeCenter r b).upper g |>.app V).hom ▷ P.X g := by
  have eq := RelativeCenter.comparison_spec (P.relativeLine r g) (P.inv g) V
  apply (cancel_epi ((r g).β V).hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact eq.symm

theorem lower_component (g : G) (V : D) :
    (β_ V.obj (P.X g)).hom =
      ((((P.decodeCenter r b).lower g)⁻¹).app V).hom ▷ P.X g ≫ ((r g).β V).inv := by
  let t := (P.decodeCenter r b).lower g
  have eq : (r g).β V ≪≫ whiskerRightIso ((I).mapIso (t.val.asIso.app V)) (P.X g) =
      (β_ V.obj (P.X g)).symm := by
    apply Iso.ext
    let := reverseBraiding C
    exact RelativeCenter.comparison_spec (P.relativeLine r g) (P.inv g) V
  exact congrArg Iso.inv eq.symm

theorem leftTree_block (p : g*h = m) (e : m*l = a) (e' : l*m = a) :
    (P.leftTree p e).hom ≫ (β_ (P.X g ⊗ P.X h) (P.X l)).hom =
      (((((P.decodeCenter r b).lower l)⁻¹).app (P.factor g h)).hom ⊗ₘ
        (P.centralExchange r b m l).hom.f.hom) ▷ P.X a ≫ (P.rightTree r p e').hom :=
  left_block _ _ _ _ _ _ (P.pairAt_exchange r b e e') (P.lower_component r b l (P.factor g h))

theorem rightTree_block (q : h*l = n) (f : g*n = a) (f' : n*g = a) :
    (P.rightTree r q f).hom ≫ (β_ (P.X g) (P.X h ⊗ P.X l)).hom =
      ((((P.decodeCenter r b).upper g).app (P.factor h l)).hom ⊗ₘ
        (P.centralExchange r b g n).hom.f.hom) ▷ P.X a ≫ (P.leftTree q f').hom :=
  right_block _ _ _ _ _ _ (P.pairAt_exchange r b f f') (P.upper_component r b g (P.factor h l))

end Frame

end CatLib.FusionGrading
