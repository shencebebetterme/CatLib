/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:09:51 +08:00
-/
import CatLib.TensorCategory.Tannaka.GenericComparison

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.Tannaka CatLib.MatrixCoefficient

universe u
variable {k : Type*} [Field k] [IsAlgClosed k] {K : Type u} [Field K]
    [Algebra k K] [NeZero (2 : K)]
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Linear k C] [LocallyFinite k C] [Simple (𝟙_ C)]
    [EssentiallySmall.{u} C] {F G : C ⥤ ModuleCat.{u} K} [F.Monoidal] [G.Monoidal]
    {z : TensorAut F} {t : TensorAut G}

example (hF : IsSuperFiberFunctorOver k F z)
    (hG : IsSuperFiberFunctorOver k G t) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (σ τ : K →ₐ[k] Ω),
      Function.Injective (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)) ∧
      ∃ e : F ⋙ ModuleCat.extendScalars σ.toRingHom ≅ G ⋙ ModuleCat.extendScalars τ.toRingHom,
        e.hom.IsMonoidal ∧ ∀ X,
          (ModuleCat.extendScalars σ.toRingHom).map (z.asIso.hom.hom.app X) ≫ e.hom.app X =
          e.hom.app X ≫ (ModuleCat.extendScalars τ.toRingHom).map (t.asIso.hom.hom.app X) :=
  hF.exists_evenIso_independent hG

#print axioms FieldExtension.form_vector
#print axioms FieldExtension.form_ext
#print axioms FieldExtension.exists_vector
#print axioms FieldExtension.tensor_ext
#print axioms FieldExtension.tensor_vector
#print axioms FieldExtension.tensor_form
#print axioms FieldExtension.tensor_form_ext
#print axioms Mixed.restrictedComparison
#print axioms Mixed.compareAt_eval
#print axioms Mixed.compareOver
#print axioms Mixed.compareOver_monoidal
#print axioms Mixed.character_even_over
#print axioms Mixed.compareOver_even
#print axioms Mixed.exists_evenIso_over
#print axioms IsSuperFiberFunctorOver.exists_evenIso_independent
