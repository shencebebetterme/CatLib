/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:58:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Algebra

/-! # Commutative induction of algebras with epimorphic unit -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory Category MonObj
set_option backward.isDefEq.respectTransparency false

variable {B N : Type*} [Category* B] [Category* N] [MonoidalCategory B] [MonoidalCategory N]

/-- The centrality equation can be checked after inserting the unit. -/
theorem central_of_unit_epi {Q : N} [MonObj Q] (Z : Center N) (e : Z.1 ⟶ Q)
    (epi : Epi (Z.1 ◁ η[Q])) : IsCentralMap Q Z e := by
  apply (cancel_epi (Z.1 ◁ η[Q])).mp
  rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality,
    HalfBraiding.naturality_assoc, ← whisker_exchange_assoc, MonObj.one_mul,
    leftUnitor_naturality, FusionCenter.halfBraiding_unit, assoc, Iso.inv_hom_id_assoc]

def induced {F : B ⥤ N} [F.Monoidal] {I : N ⥤ B} (j : F ⊣ I) (Q : Mon N) : Mon B :=
  letI := j.rightAdjointLaxMonoidal
  I.mapMon.obj Q

theorem induced_mul_counit {F : B ⥤ N} [F.Monoidal] {I : N ⥤ B} (j : F ⊣ I) (Q : Mon N) :
    let A := (induced j Q).X
    Functor.LaxMonoidal.μ F A A ≫ F.map μ[A] ≫ j.counit.app Q.X =
      (j.counit.app Q.X ⊗ₘ j.counit.app Q.X) ≫ μ[Q.X] := by
  let A := I.obj Q.X
  let e := j.counit.app Q.X
  let g := Functor.OplaxMonoidal.δ F A A ≫ (e ⊗ₘ e)
  change Functor.LaxMonoidal.μ F A A ≫
    F.map (j.homEquiv _ _ g ≫ I.map μ[Q.X]) ≫ e = _
  rw [← Adjunction.homEquiv_naturality_right]
  have eq : F.map (j.homEquiv _ _ (g ≫ μ[Q.X])) ≫ e = g ≫ μ[Q.X] :=
    (j.homEquiv _ _).symm_apply_apply _
  rw [eq]
  unfold g
  rw [assoc,Functor.Monoidal.μ_δ_assoc]

attribute [local instance] rev

theorem commutative_induced [BraidedCategory B]
    (T : B ⥤ Center N) [T.Braided]
    {I : N ⥤ B} (j : T ⋙ Center.forget N ⊣ I) (Q : Mon N)
    (epi : ∀ X, Epi ((T.obj X).1 ◁ η[Q.X])) :
    IsCommMonObj (induced j Q).X where
  mul_comm := by
    let A := (induced j Q).X
    let e : (T.obj A).1 ⟶ Q.X := j.counit.app Q.X
    let P := T ⋙ Center.forget N
    apply (j.homEquiv _ _).symm.injective
    change P.map ((β_ A A).hom ≫ μ[A]) ≫ e = P.map μ[A] ≫ e
    apply (cancel_epi (Functor.LaxMonoidal.μ P A A)).mp
    have br : Functor.LaxMonoidal.μ P A A ≫ P.map (β_ A A).hom =
        ((T.obj A).2.β (T.obj A).1).inv ≫ Functor.LaxMonoidal.μ P A A := by
      change (𝟙 _ ≫ (Functor.LaxMonoidal.μ T A A).f) ≫ (T.map (β_ A A).hom).f =
        _ ≫ 𝟙 _ ≫ (Functor.LaxMonoidal.μ T A A).f
      rw [id_comp]
      have h := congrArg Center.Hom.f (Functor.LaxBraided.braided (F := T) A A)
      change _ = (Center.braiding (T.obj A) (T.obj A)).inv.f ≫ _ at h
      rw [show (Center.braiding (T.obj A) (T.obj A)).inv.f =
          ((T.obj A).2.β (T.obj A).1).inv from IsIso.Iso.inv_hom _] at h
      exact h
    rw [P.map_comp, assoc, ← assoc, br, assoc]
    erw [induced_mul_counit j Q]
    apply (cancel_epi ((T.obj A).2.β (T.obj A).1).hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact FullCenter.product_crossing (central_of_unit_epi (T.obj A) e (epi A)) e

end CatLib.ActionEnd
