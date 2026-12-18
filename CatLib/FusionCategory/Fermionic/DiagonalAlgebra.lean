/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:27:57 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Induction
public import CatLib.FusionCategory.Witt.CentralFunctor
public import CatLib.FusionCategory.Witt.Diagonal
public import CatLib.CategoryTheory.Abelian.DeligneSemisimpleTarget

/-! # The diagonal algebra of a super-modular category -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
open DeligneTensorProduct FusionImage
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1300000
variable (B : SuperWitt.Model ℂ) [Fintype (SimpleClass B.C)]
    {P : Type 1} [Category.{0} P] [BraidedFusionCategory ℂ P]
    (T : DeligneTensorProduct.{0,1} ℂ B.C B.reverse.C P)

/-- The right adjoint applied to the unit contains exactly one copy of
each exterior pair of mutually dual simples. -/
theorem diagonal_algebra (J : P ⥤ Center B.C) [J.Braided] [J.Additive] [J.Linear ℂ]
    (e : ∀ V W : B.C, (J.obj (T.tensor.obj.obj (V,W))).1 ≅ V ⊗ W) :
    ∃ L : Mon P, IsConnectedEtaleAlgebraObject ℂ L.X ∧
      Nonempty (L.X ≅ ⨁ fun i : SimpleClass B.C =>
        T.tensor.obj.obj (i.rep, (fusionDualClass ℂ i).rep)) := by
  let := SimpleClass.fintype ℂ P
  let (A : P) : Projective A := FusionCategory.projective ℂ _
  let F := J ⋙ Center.forget B.C
  obtain ⟨R,⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint ℂ F
  let L := TensorFunctor.inducedUnitAlgebra a
  refine ⟨L, TensorFunctor.inducedUnit_connectedEtale ℂ J a, ?_⟩
  let V := fun i : SimpleClass B.C => T.tensor.obj.obj (i.rep, (fusionDualClass ℂ i).rep)
  change Nonempty (R.obj (𝟙_ B.C) ≅ ⨁ V)
  apply projective_iso_of_finrank_hom_simple ℂ
  intro c
  obtain ⟨i,j,⟨v⟩⟩ := T.exists_iso_simpleExterior (IsMultifusionCategory.semisimple (k := ℂ))
    (IsMultifusionCategory.semisimple (k := ℂ)) c.rep
  let w : F.obj (T.tensor.obj.obj (i.rep,j.rep)) ≅ i.rep ⊗ j.rep := e _ _
  rw [(Linear.homCongr ℂ (Iso.refl _) v.symm).finrank_eq,
    (Linear.homCongr ℂ (Iso.refl _) v.symm).finrank_eq, hom_finrank_symmetric ℂ (R.obj _),
    (LinearAdjunction.homEquiv ℂ a _ _).finrank_eq, (Linear.homCongr ℂ w
      (Iso.refl (𝟙_ B.C))).finrank_eq, (biproductHomLinearEquiv ℂ V _).finrank_eq,
    Module.finrank_pi_fintype]
  have dual : Module.finrank ℂ (i.rep ⊗ j.rep ⟶ 𝟙_ B.C) =
      if fusionDualClass ℂ i = j then 1 else 0 := by
    rw [(Linear.homCongr ℂ (β_ i.rep j.rep) (fusionUnitClassRepIso ℂ).symm).finrank_eq,
      hom_finrank_symmetric, eq_comm (a := fusionDualClass ℂ i)]
    change fusionMultiplicity ℂ j.rep i.rep (fusionUnitClass ℂ).rep = _
    exact_mod_cast fusionMultiplicity_unit ℂ j i
  simp only [dual, V, T.simpleExterior_hom_finrank, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end CatLib.Fermionic
