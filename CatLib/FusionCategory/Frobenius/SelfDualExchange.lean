/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:27:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FreeInduction
public import CatLib.FusionCategory.Frobenius.ExchangeAction
public import CatLib.FusionCategory.Frobenius.CenterOrbitTest

/-! # Realizing squared Frobenius quotients by self-dual simples

For a non-self-dual X take the pair (X, X*) in the Deligne square
and induce along factor exchange. The orbit is free and stable under
duality. The group order cancels from the quotient exactly.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct CategoricalGroupAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
attribute [local instance] fusionProductCategory action tensorAction

variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]
local notation "Q" => FusionProduct ℂ C C
local notation "T" => purePairs ℂ C C
local notation "L" => LinearTensorProduct ℂ C C

def pairIso (i j : SimpleClass C) :
    (pairClasses ℂ C C (i,j)).rep ≅ (T).obj (i.rep,j.rep) := by
  let c := labelEquiv ℂ C
  let a (x : SimpleClass C) : (c (c.symm x)).rep ≅ x.rep :=
    eqToIso (congrArg SimpleClass.rep (c.apply_symm_apply x))
  exact simpleEquivRepIso c c (split_of_isAlgClosed C ℂ) (split_of_isAlgClosed C ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ)) (IsMultifusionCategory.semisimple (k := ℂ))
    (ofFusion ℂ C C) (c.symm i,c.symm j) ≪≫ (ofFusionExteriorIso ℂ C C).app _ ≪≫
    (T).mapIso ((a i).prod (a j))

def dualPairIso (i : SimpleClass C) :
    (pairClasses ℂ C C (i,fusionDualClass ℂ i)).rep ≅ (T).obj (i.rep,(i.repᘁ : C)) := by
  let := simple_rightDual ℂ i.rep
  exact pairIso C i _ ≪≫ (T).mapIso ((Iso.refl i.rep).prod (SimpleClass.repOfIso (i.repᘁ : C)))

theorem free_pair (i : SimpleClass C) (nd : ¬ Nonempty (i.rep ≅ i.repᘁ)) (g : Two)
    (h : Nonempty ((act Q g).obj ((T).obj (i.rep,(i.repᘁ : C))) ≅ (T).obj (i.rep,(i.repᘁ : C)))) :
    g = 1 := by
  rcases CyclicTwo.cases g with rfl | rfl
  · rfl
  let := simple_rightDual ℂ i.rep
  let j := fusionDualClass ℂ i
  have e : (pairClasses ℂ C C (j,i)).rep ≅ (pairClasses ℂ C C (i,j)).rep :=
    pairIso C j i ≪≫ (T).mapIso ((SimpleClass.repOfIso (i.repᘁ : C)).prod (Iso.refl i.rep)) ≪≫
      h.some ≪≫ (dualPairIso C i).symm
  have pair : (j,i) = (i,j) := (pairClasses ℂ C C).injective
    (by simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩)
  exact (nd ⟨eqToIso (congrArg SimpleClass.rep (congrArg Prod.snd pair)) ≪≫
    SimpleClass.repOfIso (i.repᘁ : C)⟩).elim

def flipDual (X : C) (s : X ≅ (doubleDual C).obj X) :
    (T).obj (X,(Xᘁ : C)) ≅ ((act Q CyclicTwo.flip).obj ((T).obj (X,(Xᘁ : C))))ᘁ :=
  (T).mapIso (s.prod (Iso.refl (Xᘁ : C))) ≪≫
    (PivotalTransport.dualComparison (Mat_.embedding L) (⟨Xᘁ,X⟩ : L)).symm

theorem realize_square (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (nd : ¬ Nonempty (i.rep ≅ i.repᘁ)) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : FusionCategory ℂ A)
      (t : ∀ j : SimpleClass A, j.rep ≅ (doubleDual A).obj j.rep)
      (Y : A) (_ : Simple Y) (v : Y ≅ (doubleDual A).obj Y),
      Nonempty (Y ≅ Yᘁ) ∧ categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ v =
        (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i)) ^ 2 := by
  let := SimpleClass.fintype ℂ C
  let X := (T).obj (i.rep,(i.repᘁ : C))
  let : Simple X := Simple.of_iso (dualPairIso C i).symm
  let A := EquivariantObject Two Q
  let Y : A := (EquivariantObject.induction Two Q).obj X
  let : Simple Y := EquivariantObject.simple_induction_of_moves ℂ _ X (free_pair C i nd)
  let := SimpleClass.fintype ℂ Q
  let := SimpleClass.fintype ℂ A
  let w := simpleDoubleDualIso (C := Q) ℂ
  let t := simpleDoubleDualIso (C := A) ℂ
  let v := BalancedCover.comparison.app Y
  let u := BalancedCover.comparison.app X
  refine ⟨A,inferInstance,inferInstance,t,Y,inferInstance,v,
    selfDual_induction X CyclicTwo.flip (flipDual C i.rep (s i)),?_⟩
  have pair := squaredNorm_pair ℂ i (fusionDualClass ℂ i) (s i) (s _) w
  rw [squaredNormOfIso_congr ℂ (dualPairIso C i) _ u,Tower.norm_eq C s,
    Tower.norm_eq C s,IntrinsicSphericalization.simpleDimension_dual] at pair
  rw [EquivariantObject.globalCategoricalDim ℂ Two Q w t,categoricalDim_deligne ℂ s s w,
    norm_induction X u v,pair,Tower.norm_eq C s,mul_pow,mul_div_mul_left _ _
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Two))))]
  rw [div_pow,← sq,← sq]

end CatLib.Frobenius.DeligneExchange
