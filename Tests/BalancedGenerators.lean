/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:39:06 +08:00
-/
import CatLib.FusionCategory.Morita.BalancedSchur
import CatLib.FusionCategory.Grading.PicardNonzero

/-! # Descent and scalarity on a word of three bimodule factors -/

open CategoryTheory MonoidalCategory Limits CatLib
open scoped MonoidalLeftAction
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B) (g h l : G)

private noncomputable abbrev triple := BalancedGenerators.mul
  (BalancedGenerators.mul (BalancedGenerators.single B B (P.piece g).carrier)
    (P.product g h).outer) (P.product (g*h) l).outer

example : (triple P g h l).IsDense k :=
  ((BalancedGenerators.single_isDense k).mul (P.product g h) (P.piece g).rightBy).mul
    (P.product (g*h) l) (P.piece (g*h)).rightBy

example (a : ∀ i, (triple P g h l).obj i ⟶ (triple P g h l).obj i)
    (nat : ∀ i j f, (triple P g h l).arrow i j f → f ≫ a j = a i ≫ f)
    (act : ∀ X i, ((triple P g h l).leftIso X i).hom ≫ a ((triple P g h l).left X i) =
      X ⊴ₗ a i ≫ ((triple P g h l).leftIso X i).hom) :
    ∃ r : k, ∀ i, a i = r • 𝟙 ((triple P g h l).obj i) := by
  have hJ : (triple P g h l).IsDense k :=
    ((BalancedGenerators.single_isDense k).mul (P.product g h) (P.piece g).rightBy).mul
      (P.product (g*h) l) (P.piece (g*h)).rightBy
  exact hJ.end_scalar (P.hasInverse _) a nat act

#print axioms RelativeDeligneTensorProduct.exists_natTrans_of_restriction
#print axioms BalancedGenerators.IsDense.mul
#print axioms BalancedGenerators.IsDense.exists_module_end
#print axioms BalancedGenerators.IsDense.end_scalar
