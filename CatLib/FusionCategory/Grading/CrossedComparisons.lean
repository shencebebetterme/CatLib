/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:59:16 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedFrame

/-! # The two outer action comparisons from associativity -/

@[expose] public section
noncomputable section
namespace CatLib.LinearGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type*} [Group G] (γ : LinearGrading k C G)
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)

def cancelLine (g : G) {V W : D} (e : V.obj ⊗ P.X g ≅ W.obj ⊗ P.X g) : V ≅ W :=
  (P.chart g).toFunctor.preimageIso ((γ.component g).isoMk e)

/-- Compare the composite automorphism with the product automorphism,
sliding the object through the two lines successively. -/
def chi (g h : G) (V : D) :
    (P.twist g).obj ((P.twist h).obj V) ⊗ P.factor g h ≅
      P.factor g h ⊗ (P.twist (g*h)).obj V := by
  let Y := ((P.twist g).obj ((P.twist h).obj V)).obj
  let U := (P.factor g h).obj
  apply P.cancelLine (g*h)
  exact (α_ Y U (P.X (g*h))) ≪≫ whiskerLeftIso Y (P.factorIso g h) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (P.move g ((P.twist h).obj V)) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (P.move h V) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (P.factorIso g h).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (P.move (g*h) V).symm ≪≫ (α_ _ _ _).symm

/-- Reassociation of the three chosen generators expressed in the neutral category. -/
def omega (g h l : G) :
    (P.twist g).obj (P.factor h l) ⊗ P.factor g (h*l) ≅
      P.factor g h ⊗ P.factor (g*h) l := by
  let Y := ((P.twist g).obj (P.factor h l)).obj
  apply P.cancelLine (g*(h*l))
  exact (α_ Y (P.factor g (h*l)).obj (P.X (g*(h*l)))) ≪≫
    whiskerLeftIso _ (P.factorIso g (h*l)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (P.move g (P.factor h l)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (P.factorIso h l) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (P.factorIso g h).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (P.factorIso (g*h) l).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerLeftIso _ (eqToIso (congrArg P.X (mul_assoc g h l)))

def pairAt {g h m : G} (p : g*h = m) : (P.factor g h).obj ⊗ P.X m ≅ P.X g ⊗ P.X h :=
  whiskerLeftIso _ (eqToIso (congrArg P.X p.symm)) ≪≫ P.factorIso g h

end Frame
end CatLib.LinearGrading
