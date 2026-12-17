/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:31:32 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ExternalEnd
public import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness

/-!
# Projective generators representing faithful exact functors (EGNO p. 10)

The comparison is required to respect the universal vector. Without this
condition the representing object can have nontrivial automorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
universe u v w
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section
variable [Preadditive C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) {P : C}
    (E : ∀ X, (P ⟶ X) ≃ₗ[k] F.obj X)
    (nat : ∀ {X Y : C} (g : P ⟶ X) (f : X ⟶ Y), E Y (g ≫ f) = (F.map f).hom (E X g))

include nat in
/-- Precomposition reverses multiplication. Evaluation at the universal element
therefore identifies the natural endomorphisms with the opposite algebra. -/
def representedEndAlgEquiv : End F ≃ₐ[k] (End P)ᵐᵒᵖ := by
  let e := LinearEquiv.ofBijective _ (endEvaluation_bijective F E nat)
  let u := e.trans (E P).symm
  refine AlgEquiv.ofLinearEquiv
    (u.trans (End.linearEquiv.symm.trans (MulOpposite.opLinearEquiv k))) ?_ ?_
  · apply MulOpposite.unop_injective
    apply End.ext
    change (E P).symm (E P (𝟙 P)) = 𝟙 P
    exact (E P).symm_apply_apply _
  · intro a b
    apply MulOpposite.unop_injective
    apply End.ext
    change u (a * b) = u a ≫ u b
    have hu (t : End F) : E P (u t) = (t.asHom.app P).hom (E P (𝟙 P)) :=
      (E P).apply_symm_apply _
    apply (E P).injective
    rw [hu, nat, hu]
    have h := congrArg (fun f => ModuleCat.Hom.hom f (E P (𝟙 P))) (a.asHom.naturality (u b))
    change (a.asHom.app P).hom ((F.map (u b)).hom (E P (𝟙 P))) = _ at h
    rw [← nat, Category.id_comp, hu] at h
    exact h

include nat in
/-- A compatible isomorphism is determined by the image of the identity. -/
theorem unique_representing_iso {Q : C} (D : ∀ X, (Q ⟶ X) ≃ₗ[k] F.obj X)
    (hD : ∀ {X Y : C} (g : Q ⟶ X) (f : X ⟶ Y), D Y (g ≫ f) = (F.map f).hom (D X g)) :
    ∃! i : P ≅ Q, E Q i.hom = D Q (𝟙 Q) := by
  let a := (E Q).symm (D Q (𝟙 Q))
  let b := (D P).symm (E P (𝟙 P))
  have ha : E Q a = D Q (𝟙 Q) := (E Q).apply_symm_apply _
  have hb : D P b = E P (𝟙 P) := (D P).apply_symm_apply _
  have ab : a ≫ b = 𝟙 P := (E P).injective (by rw [nat, ha, ← hD, Category.id_comp, hb])
  have ba : b ≫ a = 𝟙 Q := (D Q).injective (by rw [hD, hb, ← nat, Category.id_comp, ha])
  exact ⟨⟨a, b, ab, ba⟩, ha, fun _ hi => Iso.ext ((E Q).injective (hi.trans ha.symm))⟩

end

/-- The representing object of an exact faithful vector-space functor is a
projective generator. Faithfulness is needed only for the generator condition. -/
theorem FiniteAbelianCategory.represented_by_projective_generator
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C] (F : C ⥤ ModuleCat.{w} k)
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)] [F.Faithful] :
    ∃ P : C, Projective P ∧ IsSeparator P ∧ ∃ E : ∀ X, (P ⟶ X) ≃ₗ[k] F.obj X,
      ∀ {X Y : C} (a : P ⟶ X) (f : X ⟶ Y), E Y (a ≫ f) = (F.map f).hom (E X a) := by
  obtain ⟨P, proj, E, nat⟩ := vectorFunctor_represented_by_projective k F
  refine ⟨P, proj, (Preadditive.isSeparator_iff P).mpr ?_, E, nat⟩
  intro X Y f hf
  apply F.map_injective
  rw [F.map_zero]
  ext x
  obtain ⟨g, rfl⟩ := (E X).surjective x
  change (F.map f).hom (E X g) = 0
  rw [← nat, hf, map_zero]

end CatLib
