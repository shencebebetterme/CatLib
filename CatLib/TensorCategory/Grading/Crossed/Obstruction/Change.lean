/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:02:03 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Obstruction.Paths
public import CatLib.CategoryTheory.Linear.ScaleIso

/-! # Changing the triple modification by an arbitrary three-cochain -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category FactorTrees FactorTransport
open FactorSquare FactorTranslation
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {G D : Type*} [Group G] [Category* D] [MonoidalCategory D] (P : CrossedSystem G D)
    {g h l m n o i j : G}

variable {k : Type*} [Field k] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (a : G → G → G → kˣ)

def scale : CrossedSystem G D :=
  { P with omega := fun g h l => scaleIsoByUnit (a g h l) (P.omega g h l) }

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem scale_omega (l : G) (p : g*h = m) (q : h*l = n) :
    ((P.scale a).omegaAt l p q).hom = (a g h l : k) • (P.omegaAt l p q).hom := by
  subst m n; rfl

theorem scale_compatible (H : P.Compatible) : (P.scale a).Compatible where
  natural := H.natural
  tensor := H.tensor
  unit := H.unit
  modification {g h l m n j} V p q d e := by
    simp only [scale_omega,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul]
    exact congrArg ((a g h l : k) • ·) (H.modification V p q d e)

theorem scale_short (b : G) (p : g*h = m) (u : l*b = o) (d : m*l = j) (w : h*o = i) :
    ((P.scale a).shortPath b p u d w).hom =
      ((a m l b * a g h o : kˣ) : k) • (P.shortPath b p u d w).hom := by
  simp only [shortPath,compose,Iso.trans_hom,whiskerLeftIso_hom,scale_omega,
    MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,smul_smul,Units.val_mul]
  rw [mul_comm]
  rfl

variable [∀ g, (P.twist g).Linear k]

theorem scale_long (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (e : g*n = j) (v : n*b = i) :
    ((P.scale a).longPath b p q u e v).hom =
      ((a h l b * a g n b * a g h l : kˣ) : k) • (P.longPath b p q u e v).hom := by
  have : ((P.scale a).R g i).Linear k := inferInstanceAs
    ((P.twist g ⋙ tensorRight (P.factor g i)).Linear k)
  simp only [longPath,Iso.trans_hom,Functor.mapIso_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
    scale_omega,Functor.map_smul,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,smul_smul,Units.val_mul,mul_assoc]
  refine congrArg (fun r : k => r • (P.longPath b p q u e v).hom) ?_
  ac_rfl

end CatLib.CrossedSystem
