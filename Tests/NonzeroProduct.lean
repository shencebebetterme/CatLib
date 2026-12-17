/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:29:57 +08:00
-/
import CatLib.FusionCategory.Grading.PicardNonzero

/-! # Nonzero pure tensors without a chosen associator or a closed ground field -/

open CategoryTheory Limits CatLib
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

example (g h : G) : ∃ m : (P.piece g).carrier, ∃ n : (P.piece h).carrier,
    ¬ IsZero ((P.product g h).tensor.obj.toFunctor.obj (m,n)) := by
  obtain ⟨m,hm⟩ := P.exists_nonzero g
  obtain ⟨n,hn⟩ := P.exists_nonzero h
  exact ⟨m,n,P.not_isZero hm hn⟩

example {g h : G} {m : (P.piece g).carrier} {n : (P.piece h).carrier}
    (hm : ¬ IsZero m) (z : IsZero ((P.product g h).tensor.obj.toFunctor.obj (m,n))) :
    IsZero n :=
  (P.isZero_iff.mp z).resolve_left hm

example (g : G) (m : (P.piece g).carrier) (hm : ¬ IsZero m)
    (s : SimpleClass (P.piece g).carrier) :
    ∃ (X : B) (q : (MonoidalCategory.MonoidalLeftAction.actionLeft _ X).obj m ⟶ s.rep), Epi q :=
  (P.hasInverse g).indecomposable.exists_translate_epi_of_not_isZero (P.piece g).semisimple hm s

#print axioms IsIndecomposableSemisimpleAction.exists_translate_epi_of_not_isZero
#print axioms BalancedBifunctor.isZero_of_isZero_pair
#print axioms BimoduleTensorProduct.not_isZero_of_indecomposable
#print axioms BimoduleTensorProduct.not_isZero
#print axioms PicardMultiplication.exists_nonzero
#print axioms PicardMultiplication.not_isZero
#print axioms PicardMultiplication.isZero_iff
