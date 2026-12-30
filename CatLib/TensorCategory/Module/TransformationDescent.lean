/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:21:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.MapAugmentation
public import CatLib.CategoryTheory.RetractFamily.NatTrans
public import CatLib.TensorCategory.ExactSequence.Central.Projection

/-! # Descent of monoidal transformations through a tensor functor

Let `F ⊣ R`. A monoidal transformation on composites with `F` respects
all morphisms between objects in the image once it respects the counit
at the unit. The projection formula reduces an arbitrary such morphism
to that single component. A generating image then gives unique descent
of a prescribed transformation.
-/

@[expose] public section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal Functor.OplaxMonoidal

set_option backward.isDefEq.respectTransparency false

variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory B]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
    {U V : D ⥤ B} [U.Monoidal] [V.Monoidal]

private theorem map_evaluation (U : D ⥤ B) [U.Monoidal] (X A : D) (p : A ⟶ 𝟙_ D) :
    μ U X A ≫ U.map (X ◁ p ≫ (ρ_ X).hom) =
      U.obj X ◁ (U.map p ≫ inv (ε U)) ≫ (ρ_ _).hom := by
  rw [U.map_comp,← μ_natural_right_assoc,whiskerLeft_comp,assoc]
  congr 1
  apply (cancel_epi (U.obj X ◁ ε U)).mp
  rw [← Functor.LaxMonoidal.right_unitality,← whiskerLeft_comp_assoc,IsIso.hom_inv_id,whiskerLeft_id,id_comp]

section
variable [RightRigidCategory C]
include a

@[reassoc] private theorem project_evaluation (U : D ⥤ B) [U.Monoidal] (X : C) :
    μ (F ⋙ U) X (R.obj (𝟙_ D)) ≫
        U.map (F.map (project a X).hom ≫ a.counit.app (F.obj X)) =
      U.obj (F.obj X) ◁ (U.map (a.counit.app (𝟙_ D)) ≫ inv (ε U)) ≫ (ρ_ _).hom := by
  rw [comp_μ,assoc,← U.map_comp,project_counit,Functor.Monoidal.μ_δ_assoc]
  exact map_evaluation _ _ _ _

variable (i : F ⋙ U ⟶ F ⋙ V) [i.IsMonoidal]
    (compat : i.app (R.obj (𝟙_ D)) ≫ V.map (a.counit.app (𝟙_ D)) ≫ inv (ε V) =
      U.map (a.counit.app (𝟙_ D)) ≫ inv (ε U))

include compat in
private theorem project_naturality (Y : C) :
    U.map (F.map (project a Y).hom ≫ a.counit.app (F.obj Y)) ≫ i.app Y =
      i.app (Y ⊗ R.obj (𝟙_ D)) ≫ V.map (F.map (project a Y).hom ≫ a.counit.app (F.obj Y)) := by
  apply (cancel_epi (μ (F ⋙ U) Y (R.obj (𝟙_ D)))).mp
  rw [NatTrans.IsMonoidal.tensor_assoc,project_evaluation_assoc,project_evaluation]
  dsimp only [Functor.comp_obj]
  rw [tensorHom_comp_whiskerLeft_assoc,compat,tensorHom_def',assoc,rightUnitor_naturality]

include compat in
/-- Naturality on the full image follows from compatibility with a single
counit component. The transformation need not be an isomorphism. -/
theorem naturality_of_counit {X Y : C} (f : F.obj X ⟶ F.obj Y) :
    U.map f ≫ i.app Y = i.app X ≫ V.map f := by
  let g := a.homEquiv X (F.obj Y) f ≫ (project a Y).inv
  have e : f = F.map g ≫ F.map (project a Y).hom ≫ a.counit.app (F.obj Y) := by
    rw [← assoc,← F.map_comp]
    simp only [g,assoc,Iso.inv_hom_id,comp_id]
    exact ((a.homEquiv _ _).symm_apply_apply f).symm
  rw [e,U.map_comp,assoc,project_naturality a i compat]
  rw [← assoc,show U.map (F.map g) ≫ i.app _ = _ from i.naturality g,assoc,Functor.comp_map,← V.map_comp]

end

omit [MonoidalCategory C] [F.Monoidal] in
include a in
/-- Compatibility with the counit is necessary for descent of a
monoidal transformation. -/
theorem counit_of_whiskerLeft (j : U ⟶ V) [j.IsMonoidal] :
    (Functor.whiskerLeft F j).app (R.obj (𝟙_ D)) ≫
      V.map (a.counit.app (𝟙_ D)) ≫ inv (ε V) =
      U.map (a.counit.app (𝟙_ D)) ≫ inv (ε U) := by
  have e : j.app (𝟙_ D) ≫ inv (ε V) = inv (ε U) := by
    apply (cancel_epi (ε U)).mp
    rw [NatTrans.IsMonoidal.unit_assoc,IsIso.hom_inv_id,IsIso.hom_inv_id]
  rw [Functor.whiskerLeft_app,← j.naturality_assoc]
  exact congrArg (U.map (a.counit.app (𝟙_ D)) ≫ ·) e

section
variable [RightRigidCategory C] [Preadditive D] [Preadditive B] [MonoidalPreadditive B]
  [U.Additive] [V.Additive] (g : RetractPres.Generates F.obj)
include a g

/-- A prescribed monoidal comparison on the image descends uniquely if
and only if it respects the counit at the unit object. -/
theorem unique_descent_iff (i : F ⋙ U ≅ F ⋙ V) [i.hom.IsMonoidal] :
    (∃! j : U ≅ V, j.hom.IsMonoidal ∧ Functor.whiskerLeft F j.hom = i.hom) ↔
      i.hom.app (R.obj (𝟙_ D)) ≫ V.map (a.counit.app (𝟙_ D)) ≫ inv (ε V) =
        U.map (a.counit.app (𝟙_ D)) ≫ inv (ε U) := by
  constructor
  · rintro ⟨j,⟨mj,e⟩,_⟩
    rw [← e]
    exact counit_of_whiskerLeft a j.hom
  intro h
  obtain ⟨j,hj⟩ := g.exists_natIso (G := U) (G' := V) (fun X => i.app X)
    (fun f => naturality_of_counit a i.hom h f)
  have e : Functor.whiskerLeft F j.hom = i.hom := NatTrans.ext (funext hj)
  refine ⟨j,⟨g.isMonoidal j.hom (by rw [e]; infer_instance),e⟩,?_⟩
  rintro l ⟨_,el⟩
  exact Iso.ext (g.natTrans_ext (fun X => congrArg (fun t => t.app X) (el.trans e.symm)))

/-- Two specified factorizations induce the same character exactly when
there is a unique monoidal isomorphism intertwining their comparisons.
Fixing the comparisons matters here. -/
theorem factorCharacter_eq_iff [R.LaxMonoidal] [a.IsMonoidal]
    {T : C ⥤ B} [T.LaxMonoidal] (i : F ⋙ U ≅ T) (j : F ⋙ V ≅ T)
    [i.hom.IsMonoidal] [j.hom.IsMonoidal] :
    factorCharacter a i = factorCharacter a j ↔
      ∃! l : U ≅ V, l.hom.IsMonoidal ∧ Functor.whiskerLeft F l.hom ≫ j.hom = i.hom := by
  have m : (i ≪≫ j.symm).hom.IsMonoidal := by
    simp only [Iso.trans_hom,Iso.symm_hom]
    infer_instance
  have e (l : U ≅ V) :
      Functor.whiskerLeft F l.hom ≫ j.hom = i.hom ↔
        Functor.whiskerLeft F l.hom = (i ≪≫ j.symm).hom := by
    symm
    rw [← cancel_mono j.hom,Iso.trans_hom,Iso.symm_hom,assoc,Iso.inv_hom_id,comp_id]
  have ext : factorCharacter a i = factorCharacter a j ↔
      (factorCharacter a i).hom = (factorCharacter a j).hom :=
    ⟨fun h => congrArg Mon.Hom.hom h,Mon.Hom.ext⟩
  conv_rhs => simp only [e]
  rw [unique_descent_iff a g,ext,factorCharacter_hom,factorCharacter_hom,
    ← cancel_epi (i.hom.app (R.obj (𝟙_ D))),i.hom_inv_id_app_assoc,
    Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,assoc]
  exact eq_comm

end
end CatLib.TensorFunctor
