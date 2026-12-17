/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:05:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TurnedCap
public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding

/-! # Bending crossings in either direction -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

namespace Operator
variable {r} {A : Operator r X} {B : Operator r Y} {F : Operator r Z} {G : Operator r D}

def Pair (A : Operator r X) (B : Operator r Y) (a : ExactPairing X Y) : Prop :=
  Good (unit r) (A.pair B) a.coevaluation' ∧ Good (B.pair A) (unit r) a.evaluation'

def Cross (A : Operator r X) (B : Operator r Y) : Prop :=
  Good (A.pair B) (B.pair A) (β_ X Y).hom ∧ Good (B.pair A) (A.pair B) (β_ X Y).inv

def Both (A : Operator r X) (B : Operator r Y) := Cross A B ∧ Cross B A

theorem Both.symm (h : Both A B) : Both B A := ⟨h.2,h.1⟩

section
variable {K : Type*} [Category* K] [MonoidalCategory K] [BraidedCategory K]

theorem cross_left_dual (X D T : K) [ExactPairing D X] :
    (β_ T D).hom = tensorLeftHomEquiv (T ⊗ D) D X T
      ((α_ X T D).inv ≫ (β_ T X).inv ▷ D ≫ (α_ T X D).hom ≫ T ◁ ε_ D X ≫ (ρ_ T).hom) := by
  apply (tensorLeftHomEquiv (T ⊗ D) D X T).symm.injective
  rw [Equiv.symm_apply_apply]
  change X ◁ (β_ T D).hom ≫ (α_ X D T).inv ≫ ε_ D X ▷ T ≫ (λ_ T).hom = _
  apply (cancel_epi ((α_ T X D).inv ≫ (β_ T X).hom ▷ D ≫ (α_ X T D).hom)).mp
  have nat := braiding_naturality_right_assoc T (ε_ D X) (λ_ T).hom
  simpa [braiding_tensor_right_hom,Category.assoc,← comp_whiskerRight_assoc] using nat.symm

theorem inv_cross_left_dual (X D T : K) [ExactPairing D X] :
    (β_ D T).inv = tensorLeftHomEquiv (T ⊗ D) D X T
      ((α_ X T D).inv ≫ (β_ X T).hom ▷ D ≫ (α_ T X D).hom ≫ T ◁ ε_ D X ≫ (ρ_ T).hom) :=
  @cross_left_dual K _ _ (reverseBraiding K) X D T _

end

variable {a : ExactPairing X Y} {b : ExactPairing Y X}

theorem Pair.right {f : Z ⊗ X ⟶ D} (h : Pair A B a) (l : Good (F.pair A) G f) :
    Good F (G.pair B) (@tensorRightHomEquiv C _ _ _ _ _ _ a f) :=
  (Operator.right F).2.comp ((h.1.whiskerLeft F).comp
    ((assoc F A B).2.comp (l.whiskerRight B)))

theorem Pair.left {f : Y ⊗ Z ⟶ D} (h : Pair A B a) (l : Good (B.pair F) G f) :
    Good F (A.pair G) (@tensorLeftHomEquiv C _ _ _ _ _ _ a f) :=
  (Operator.left F).2.comp ((h.1.whiskerRight F).comp
    ((assoc A B F).1.comp (l.whiskerLeft A)))

theorem Both.dual (h : Both A F) (ha : Pair A B a) (hb : Pair B A b) : Both B F := by
  have hr {f : Z ⊗ X ⟶ X ⊗ Z} (hf : Good (F.pair A) (A.pair F) f) :=
    ha.right ((assoc B F A).1.comp ((hf.whiskerLeft B).comp
      ((assoc B A F).2.comp ((ha.2.whiskerRight F).comp (left F).1))))
  have hl {f : X ⊗ Z ⟶ Z ⊗ X} (hf : Good (A.pair F) (F.pair A) f) :=
    hb.left ((assoc A F B).2.comp ((hf.whiskerRight B).comp
      ((assoc F A B).1.comp ((hb.2.whiskerLeft F).comp (right F).1))))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [@braiding_dual_mate C _ _ _ X Y Z a]
    exact hr h.1.2
  · rw [@inv_cross_left_dual C _ _ _ X Y Z b]
    exact hl h.1.1
  · rw [@cross_left_dual C _ _ _ X Y Z b]
    exact hl h.2.2
  · rw [@inverse_braiding_dual_mate C _ _ _ X Y Z a]
    exact hr h.2.1

end Operator

end CatLib.Frobenius.Alexander
