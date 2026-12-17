/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:51:37 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation

/-! # Detecting invertible comparisons at a projective generator -/

@[expose] public section
namespace CatLib.TensorPresentation
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

/-- A comparison of right-exact additive functors is invertible as soon
as it is invertible at a projective generator. -/
theorem isIso_of_generator {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteColimits F]
    [PreservesFiniteColimits G] {P : A} [Projective P] (gen : GeneratesByFiniteSums P)
    (s : F ⟶ G) [IsIso (s.app P)] : IsIso s := by
  have comm (a : P ⟶ P) : G.map a ≫ inv (s.app P) = inv (s.app P) ≫ F.map a := by
    apply (cancel_mono (s.app P)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, s.naturality,
      IsIso.inv_hom_id_assoc]
  obtain ⟨r, hr, _⟩ := TensorPresentation.existsUnique_natTrans P gen (inv (s.app P)) comm
  refine ⟨r, TensorPresentation.natTrans_ext P gen ?_, TensorPresentation.natTrans_ext P gen ?_⟩
  · simp [hr]
  · simp [hr]

end CatLib.TensorPresentation
