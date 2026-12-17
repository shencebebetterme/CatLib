/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:58:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotBundles
public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
import Mathlib.RingTheory.Valuation.Integral

/-! # Typed ribbon diagrams and bounded linear combinations

A test against all linear forms avoids choosing a presentation of a
linear combination. A test on a composite reduces, by bilinearity, to
tests on the two separate pieces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory

abbrev ExtraArrows (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :=
  ∀ A B : Shape C, (A.eval ⟶ B.eval) → Prop

variable (p : PivotalStructure C) (R : ExtraArrows C)

inductive Tangle : (A B : Shape C) → (A.eval ⟶ B.eval) → Prop where
  | change {A B f} : R A B f → Tangle A B f
  | move {A B e} : Bundle.Reorder A B e → Tangle A B e.hom
  | cup (A : Shape C) : Tangle .one (.prod A A.dual) (η_ A.eval ((A.eval)ᘁ))
  | cap (A : Shape C) : Tangle (.prod A.dual A) .one (ε_ A.eval ((A.eval)ᘁ))
  | turn (A : Shape C) : Tangle .one (.prod A.dual A) (bidualCup (p.iso.app A.eval))
  | close (A : Shape C) : Tangle (.prod A A.dual) .one (pivotalCap p A.eval)
  | comp {A B D f g} : Tangle A B f → Tangle B D g → Tangle A D (f ≫ g)
  | tensor {A B D E f g} : Tangle A B f → Tangle D E g →
      Tangle (.prod A D) (.prod B E) (f ⊗ₘ g)

variable (k) in
def IntegralLinks : Prop :=
  ∀ f : 𝟙_ C ⟶ 𝟙_ C, Tangle p R .one .one f →
    IsIntegral ℤ ((TensorCategory.unitEndEquiv C k).symm (End.of f))

variable (w : AbsoluteValue k ℝ≥0)

def Expansion (A B : Shape C) (f : A.eval ⟶ B.eval) : Prop :=
  ∀ L : (A.eval ⟶ B.eval) →ₗ[k] k, (∀ g, Tangle p R A B g → w (L g) ≤ 1) → w (L f) ≤ 1

namespace Expansion
variable {p R w} {A B D E : Shape C} {f : A.eval ⟶ B.eval}

theorem pure (h : Tangle p R A B f) : Expansion p R w A B f :=
  fun _ hl => hl _ h

theorem move {e} (h : Bundle.Reorder A B e) : Expansion p R w A B e.hom := pure (.move h)

theorem id (A : Shape C) : Expansion p R w A A (𝟙 _) := move (.refl A)

theorem comp (h : Expansion p R w A B f) {g} (h' : Expansion p R w B D g) :
    Expansion p R w A D (f ≫ g) := by
  intro L hl
  apply h (L.comp (Linear.rightComp k A.eval g))
  intro a ha
  exact h' (L.comp (Linear.leftComp k D.eval a)) (fun b hb => hl _ (ha.comp hb))

theorem tensor (h : Expansion p R w A B f) {g} (h' : Expansion p R w D E g) :
    Expansion p R w (.prod A D) (.prod B E) (f ⊗ₘ g) := by
  intro L hl
  let m := tensorHomLinear₂ k A.eval B.eval D.eval E.eval
  apply h (L.comp (m.flip g))
  intro a ha
  exact h' (L.comp (m a)) (fun b hb => hl _ (ha.tensor hb))

theorem scale {a : k} (ha : w a ≤ 1) (h : Expansion p R w A B f) :
    Expansion p R w A B (a • f) := by
  intro L hl
  rw [map_smul,smul_eq_mul,map_mul]
  exact (mul_le_of_le_one_left zero_le ha).trans (h L hl)

theorem sum (hw : IsNonarchimedean w) {ι : Type*} [Fintype ι]
    (u : ι → (A.eval ⟶ B.eval)) (h : ∀ i, Expansion p R w A B (u i)) :
    Expansion p R w A B (∑ i, u i) := by
  intro L hl
  rw [map_sum]
  rcases isEmpty_or_nonempty ι with h0|h0
  · simp
  exact (hw.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun i _ => h i L hl)

theorem integral_le (hw : IsNonarchimedean w) {a : k} (ha : IsIntegral ℤ a) : w a ≤ 1 := by
  let v : Valuation k ℝ≥0 := {
    toFun := w
    map_zero' := map_zero w
    map_one' := map_one w
    map_mul' := map_mul w
    map_add_le_max' := hw }
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp (ha.tower_top (A := v.integer))

theorem bound (hw : IsNonarchimedean w) (hL : IntegralLinks k p R)
    {a : k} (h : Expansion p R w .one .one (a • 𝟙 (𝟙_ C))) : w a ≤ 1 := by
  let L : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k :=
    (TensorCategory.unitEndEquiv C k).symm.toLinearMap.comp End.linearEquiv.symm.toLinearMap
  have H := h L (fun g hg => integral_le hw (hL g hg))
  exact (show w a = w (L (a • 𝟙 (𝟙_ C))) from
    congrArg w ((TensorCategory.unitEndEquiv C k).symm_apply_apply a).symm).trans_le H

end Expansion
end CatLib.Frobenius.Contraction
