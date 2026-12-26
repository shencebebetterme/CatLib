/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Monoidal transformations of functors of two variables and their restrictions to the two factors.
-/
public import CatLib.TensorCategory.Presentable.CentralFunctor
public import CatLib.TensorCategory.Presentable.Central

@[expose] public section
/-! # Transformations of functors of two variables from their restrictions -/

noncomputable section

namespace CatLib.TwoCategory.MonoidalBimodule

open CategoryTheory MonoidalCategory CatLib.TensorCategory PrTensorLemmas
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z]
  {F F' : C × D ⥤ Z} [F.Monoidal] [F'.Monoidal]

variable [BraidedCategory Z]

variable [BraidedCategory C] [BraidedCategory D]

omit [BraidedCategory C] [BraidedCategory D] in
/-- A monoidal functor of two variables with the values `T X ⊗ S Y` restricts to `T` and to `S`. -/
theorem exists_section_isos {T : C ⥤ Z} {S : D ⥤ Z} [T.Monoidal] [S.Monoidal]
    (i : F ≅ T.prod S ⋙ tensor Z) (hi : NatTrans.IsMonoidal i.hom) :
    (∃ t : Prod.sectL C (𝟙_ D) ⋙ F ≅ T, NatTrans.IsMonoidal t.hom) ∧
      ∃ s : Prod.sectR (𝟙_ C) D ⋙ F ≅ S, NatTrans.IsMonoidal s.hom := by
  have h₁ := isMonoidal_sectLCompProdCompTensorIso T S rfl (fun _ _ => rfl)
  have h₂ := isMonoidal_sectRCompProdCompTensorIso T S rfl (fun _ _ => rfl)
  refine ⟨⟨Functor.isoWhiskerLeft _ i ≪≫ sectLCompProdCompTensorIso T S, ?_⟩,
    ⟨Functor.isoWhiskerLeft _ i ≪≫ sectRCompProdCompTensorIso T S, ?_⟩⟩
  · rw [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  · rw [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance

end CatLib.TwoCategory.MonoidalBimodule

end
