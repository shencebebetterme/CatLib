/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:40:09 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TensorPresentation
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Changing the coefficient of a tensor presentation

Two tools for EGNO 2.5.4. A left adjoint of a linear functor is linear.
An isomorphism intertwining the endomorphism actions carries the whole
balanced universal property to the new coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Preadditive
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A left adjoint inherits linearity from the right adjoint. -/
theorem linear_of_right_adjoint (k : Type*) [CommRing k] [Linear k C] [Linear k D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [G.Linear k] : F.Linear k := by
  apply (Functor.linear_iff k F).mpr
  intro X r
  apply (a.homEquiv X (F.obj X)).injective
  rw [← Category.comp_id (F.map _), a.homEquiv_naturality_left]
  simp [Adjunction.homEquiv_apply, Linear.smul_comp, Linear.comp_smul]

namespace TensorPresentation

variable {P : C} {F : C ⥤ D} [F.Additive] (T : TensorPresentation P F) {V : D}

/-- Replace the coefficient by an isomorphic one with a specified compatible action. -/
def changeCoefficient (e : V ≅ T.V) (act : End P →+* End V)
    (h : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (T.action a).asHom) :
    TensorPresentation P F where
  V := V
  action := act
  pair X :=
    { toFun := fun x => e.hom ≫ T.pair X x
      map_zero' := by simp
      map_add' := by simp [comp_add] }
  balance X a x := by
    change e.hom ≫ T.pair X (a ≫ x) = _ ≫ e.hom ≫ T.pair X x
    rw [T.balance, ← Category.assoc (act _).asHom, h, Category.assoc]
  naturality x f := by
    change e.hom ≫ T.pair _ (x ≫ f) = (e.hom ≫ T.pair _ x) ≫ F.map f
    rw [T.naturality, Category.assoc]
  universal {X Y} b hb := by
    let c : (P ⟶ X) →+ (T.V ⟶ Y) :=
      { toFun := fun x => e.inv ≫ b x
        map_zero' := by simp
        map_add' := by simp [comp_add] }
    have hc (a : P ⟶ P) (x : P ⟶ X) :
        c (a ≫ x) = (T.action (.of a)).asHom ≫ c x := by
      apply (cancel_epi e.hom).mp
      change e.hom ≫ e.inv ≫ b (a ≫ x) = e.hom ≫ _ ≫ e.inv ≫ b x
      rw [e.hom_inv_id_assoc, hb, ← Category.assoc e.hom, ← h, Category.assoc, e.hom_inv_id_assoc]
    obtain ⟨g, hg, unique⟩ := T.universal c hc
    refine ⟨g, fun x => ?_, fun m hm => unique _ (fun x => ?_)⟩
    · change (e.hom ≫ T.pair X x) ≫ g = b x
      rw [Category.assoc, hg]
      exact e.hom_inv_id_assoc _
    · apply (cancel_epi e.hom).mp
      rw [← Category.assoc]
      exact (hm x).trans (e.hom_inv_id_assoc (b x)).symm

end TensorPresentation
end CatLib
