/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:27:20 +08:00
-/
import CatLib.FusionCategory.Rigidity.ConventionalComplex

/-! # The relative resolution and the ordinary Davydov–Yetter complex -/

open CatLib CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} {D : Type*} [Category* C] [Category.{v} D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
    [F.Additive] [F.Linear k] [∀ X Y : D, Module.Finite k (X ⟶ Y)]
    (A B : RelativeCenter F) [HasRightDual B]

example (n : ℕ) (t : Multilinear.term k F A B n) :
    (Multilinear.d k F A B n t).val = Multilinear.differential A B t.val :=
  Multilinear.d_apply k F A B n t

example (n : ℕ) :
    withCoefficients k F A B n ≃ₗ[k] (Multilinear.complex k F A B).homology n :=
  Multilinear.cohomologyEquiv k F A B n

example (n : ℕ) :
    cohomology k F n ≃ₗ[k]
      (Multilinear.complex k F (𝟙_ (RelativeCenter F)) (𝟙_ (RelativeCenter F))).homology n :=
  Multilinear.cohomologyEquiv k F _ _ n

example [CharZero k] {n : ℕ} (hn : 0 < n) :
    IsZero ((Multilinear.complex k F A B).homology n) :=
  Multilinear.ocneanu k F A B hn

#print axioms CatLib.DavydovYetter.Multilinear.comparison_d
#print axioms CatLib.DavydovYetter.Multilinear.differential_sq
#print axioms CatLib.DavydovYetter.Multilinear.d_apply
#print axioms CatLib.DavydovYetter.Multilinear.comparisonIso
#print axioms CatLib.DavydovYetter.Multilinear.cohomologyEquiv
#print axioms CatLib.DavydovYetter.Multilinear.ocneanu
