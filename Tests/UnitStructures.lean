/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:05:45 +08:00
-/
import papers.P2006_Kock_UnitsInMonoidalCategories.Main

/-! # Unit constraints without a chosen unit and the two categories of units -/

open CatLib CategoryTheory CatLib.TensorReassociation
noncomputable section

section
variable {C : Type*} [Category* C] (A : TensorReassociation C) [A.Coherent] {I J : C}

-- An arbitrary pair of natural isomorphisms suffices for existence.
example (L : A.tensorLeft I ≅ 𝟭 C) (R : A.tensorRight I ≅ 𝟭 C) : Nonempty (A.LR I) :=
  ⟨(Saavedra.ofUnitors L R).toLR⟩

-- Start with just the multiplication and the usual cancellation hypotheses.
example (m : A.tensor I I ≅ I) [(A.tensorLeft I).Full] [(A.tensorLeft I).Faithful]
    [(A.tensorRight I).Full] [(A.tensorRight I).Faithful] :
    ∃! U : A.LR I, U.left.app I = m := by
  let S : A.Saavedra I := ⟨m, .ofFullyFaithful _, .ofFullyFaithful _⟩
  have hm : S.toLR.left.app I = m := congrArg Saavedra.mul S.toLR_toSaavedra
  exact ⟨S.toLR, hm, fun U h => LR.ext_left (congrArg Iso.hom (h.trans hm.symm))⟩

example (U : A.LR I) (V : A.LR J) (f : I ⟶ J)
    (h : ∀ Y, A.right f Y ≫ V.left.hom.app Y = U.left.hom.app Y) : IsIso f := by
  rw [(U.left_iff_eq_comparison V f).mp (h J)]
  infer_instance

example : Cat.of A.LRUnit ≅ Cat.of A.SaavedraUnit := A.unitCategoryIso

example (U V : A.SaavedraUnit) : Unique (U ⟶ V) := inferInstance

example (I : C) : A.Saavedra I ≃ A.GentlePoint I := A.pointEquiv I

end

section
variable {C H : Type*} [Category* C] [Category* H] [∀ i j : H, Unique (i ⟶ j)]
    {A : TensorReassociation C} {B : TensorReassociation H} [A.Coherent] [B.Coherent]
    {F : H ⥤ C} (p : B.Comparison A F) (i : H)

-- No fixed index or global unit is built into the functor.
example (h : A.Cancellable (F.obj i)) : H ≌ A.LRUnit :=
  p.fairEquivalence ((A.gentle_iff F i).mpr h) i

example (h : A.Gentle F) :
    (p.fairEquivalence h i).functor ⋙ LRUnit.forget A = F := rfl

end

#print axioms LR.monoidal
#print axioms LR.self
#print axioms LR.left_tensor
#print axioms LR.right_tensor
#print axioms triangle_of_unitors
#print axioms Saavedra.ofUnitors
#print axioms Saavedra.toLR
#print axioms LR.toSaavedra_toLR
#print axioms Saavedra.toLR_toSaavedra
#print axioms unitEquiv
#print axioms LR.ext_left
#print axioms LR.ext_right
#print axioms tensorCancellable_iff_isIso
#print axioms LR.left_iff_right
#print axioms LR.compatible_iff_saavedra
#print axioms LR.existsUnique_compatible
#print axioms LRUnit.uniqueHom
#print axioms SaavedraUnit.uniqueHom
#print axioms unitCategoryIso
#print axioms lrToSaavedra_forget
#print axioms saavedraToLR_forget
#print axioms LR.tensor_left
#print axioms LR.tensor_right
#print axioms Saavedra.tensor_mul
#print axioms LRUnit.forgetComparison
#print axioms AdditiveExample.bimorphism_not_cancellable
#print axioms SaavedraMonoid.categoryIso
#print axioms gentle_iff
#print axioms LRUnit.gentle
#print axioms pointEquiv
#print axioms Saavedra.compatible_iff_point
#print axioms Comparison.fairUnit
#print axioms Comparison.fairComparison_forget
#print axioms Comparison.fairEquivalence
#print axioms Comparison.fair_square
#print axioms FairExample.equivalent_not_isomorphic
