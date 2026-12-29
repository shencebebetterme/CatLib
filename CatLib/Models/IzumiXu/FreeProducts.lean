/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:56:39 +08:00
-/
module

public import CatLib.Models.IzumiXu.FixedProducts
public import CatLib.FusionCategory.Grothendieck.TensorComponents

/-! # Products meeting the free orbit

With one induced factor, Frobenius reciprocity replaces that factor
by the line of degree 1. Restriction replaces the other occurrences
of the free orbit by the sum of the two nonidentity invertible lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Reflection
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject FusionMultiplicity
open CatLib.CyclicTwo (Two)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


open Limits
attribute [local instance] Abelian.hasFiniteBiproducts

def point (a i : Label) : ℕ := if i = a then 1 else 0

def restriction (a : Fin 5) (i : Label) : ℕ :=
  if a = 2 then point 1 i + point 2 i else point (label a) i

def components (X : Base) (i : Label) : ℕ :=
  Module.finrank ℂ ((labels .six i).rep ⟶ X)

theorem line_components (a : Label) : components (L a) = point a := by
  funext i
  unfold components point
  change Module.finrank ℂ ((SimpleClass.of (L i)).rep ⟶ L a) = _
  rw [(Linear.homCongr ℂ (SimpleClass.repOfIso (L i)) (Iso.refl (L a))).finrank_eq,
    finrank_hom_simple_simple ℂ]
  by_cases h : i = a
  · subst a; simp
  · rw [ite_eq_right h,ite_eq_right (fun e => h (line_injective e))]

theorem carrier (a : Fin 5) : components (model a).obj = restriction a := by
  funext i
  rw [model,restriction]
  split
  · change Module.finrank ℂ ((labels .six i).rep ⟶ ⨁ orbit Two (L 1)) = _
    rw [Semisimple.finrank_hom_biproduct_eq_sum,sum_two]
    rw [← line_components 1,← line_components 2]
    exact congrArg₂ (· + ·)
      (Linear.homCongr ℂ (Iso.refl _) ((oneIso Two Base).app (L 1))).finrank_eq
      (Linear.homCongr ℂ (Iso.refl _) flipIso.symm).finrank_eq
  · exact congrFun (line_components (label a)) i

theorem base_product (X Y Z : Base) :
    fusionMultiplicity ℂ X Y Z = FusionTable.tensorHomDimension (rule .six)
      (components X) (components Y) (components Z) := by
  rw [fusionMultiplicity_components ℂ (labels .six),
    show categoryTable ℂ (labels .six) = rule .six from funext fun a => funext fun b =>
      funext (table .six a b)]
  rfl

theorem entry_formulas :
    ∀ a b : Fin 5, FusionTable.tensorHomDimension (rule .six)
       (point 1) (restriction a) (restriction b) = row 2 a b ∧
      FusionTable.tensorHomDimension (rule .six)
       (restriction a) (point 1) (restriction b) = row a 2 b ∧
      FusionTable.tensorHomDimension (rule .six)
       (restriction a) (restriction b) (point 1) = row a b 2 := by
  decide +kernel


theorem product (a b c : Fin 5) :
    fusionMultiplicity ℂ (model a) (model b) (model c) = row a b c := by
  have m : model 2 = (induction Two Base).obj (L 1) := rfl
  by_cases ha : a = 2
  · subst a
    rw [m,multiplicity_induction_left,base_product,line_components,carrier,carrier]
    exact (entry_formulas b c).1
  by_cases hb : b = 2
  · subst b
    rw [m,multiplicity_induction_right,base_product,line_components,carrier,carrier]
    exact (entry_formulas a c).2.1
  by_cases hc : c = 2
  · subst c
    rw [m,multiplicity_induction,base_product,line_components,carrier,carrier]
    exact (entry_formulas a b).2.2
  · simpa only [model,ha,hb,hc,ite_false] using (lift_product ha hb hc)

end CatLib.IzumiXu.Reflection
