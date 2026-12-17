/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:18:51 +08:00
-/
import CatLib.FusionCategory.Rigidity.CentralCoefficients

/-! # Clients of the coefficient adjunction for a tensor functor -/

open CategoryTheory MonoidalCategory CatLib CatLib.DavydovYetter

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [F.Additive] [F.Linear k] [∀ X Y : D, Module.Finite k (X ⟶ Y)]
  {P Q : RelativeCenter F} [HasRightDual Q]

example (u : P.1 ⟶ Q.1) :
    ∃! f : P ⟶ (step k F).obj Q, f.f ≫ Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom = u := by
  let e := centralCoefficientEquiv k F P Q
  exact ⟨e.symm u, e.apply_symm_apply u, fun _ h => e.injective (h.trans (e.apply_symm_apply u).symm)⟩

example (u : P.1 ⟶ Q.1) :
    ((centralCoefficientEquiv k F P Q).symm u).f ≫ Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom = u :=
  (centralCoefficientEquiv k F P Q).apply_symm_apply u

#print axioms RelativeCenter.projection_bijective
#print axioms coinducedUnitEquiv_apply
#print axioms centralCoefficientEquiv
#print axioms centralCoefficientEquiv_apply
#print axioms centralCoefficientEquiv_naturality_left
#print axioms centralCoefficientEquiv_naturality_right
