/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:38:36 +08:00
-/
import CatLib.FusionCategory.Grading.ProductRepresentatives

/-! Transport on arbitrary systems of representatives, with no pentagon hypothesis. -/

noncomputable section
open CategoryTheory CatLib
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)}
    [Category.{u} B] [FusionCategory k B] (P Q : PicardMultiplication k G B)

example (h : P.classOf = Q.classOf) :
    ∃ m : P.Pairings, Nonempty ((P.withProducts m).ProductIso Q) :=
  P.exists_productIso Q h

example (m : P.Pairings) (i : (P.withProducts m).ProductIso Q) :
    P.classOf = Q.classOf :=
  (P.exists_productIso_iff Q).mp ⟨m,⟨i⟩⟩

example (J : ∀ g, BimoduleCategoryEquivalence B B (P.piece g).carrier (Q.piece g).carrier)
    (g : G) : (P.pullProductIso Q J).J g = J g := rfl

#print axioms CatLib.BalancedBifunctor.isLinearIso_postcompose_comp
#print axioms CatLib.BimoduleTensorProduct.ofTargetEquivalence_symm_cancel
#print axioms CatLib.PicardMultiplication.pullProductIso
#print axioms CatLib.PicardMultiplication.exists_productIso
#print axioms CatLib.PicardMultiplication.exists_productIso_iff
