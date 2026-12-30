/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:37:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.MapAugmentation

/-! # Algebra maps induced by monoidal triangles

For a triangle over a common source the right adjoints send the tensor
units to algebras in that source. Mating the triangle gives a map between
these algebras. This construction preserves identity triangles and pasting.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false

variable {C D B P : Type*} [Category* C] [Category* D] [Category* B] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory B] [MonoidalCategory P]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    {T : C ⥤ B} [T.Monoidal] {S : B ⥤ C} [S.LaxMonoidal] (b : T ⊣ S) [b.IsMonoidal]
    {Q : C ⥤ P} [Q.Monoidal] {N : P ⥤ C} [N.LaxMonoidal] (c : Q ⊣ N) [c.IsMonoidal]
    {U : D ⥤ B} [U.Monoidal] {V : B ⥤ P} [V.Monoidal]
    (i : F ⋙ U ≅ T) (j : T ⋙ V ≅ Q) [i.hom.IsMonoidal] [j.hom.IsMonoidal]

/-- The mate of the monoidal triangle, evaluated at the tensor unit. -/
def factorAlgebraMap : R.mapMon.obj (Mon.trivial D) ⟶ S.mapMon.obj (Mon.trivial B) :=
  b.mapMon.homEquiv _ _ (factorCharacter a i)

/-- Evaluation under the second adjunction recovers the character of the triangle. -/
@[reassoc] theorem factorAlgebraMap_counit :
    T.map (factorAlgebraMap a b i).hom ≫ b.counit.app (𝟙_ B) = (factorCharacter a i).hom := by
  have e := (b.mapMon.homEquiv (R.mapMon.obj (Mon.trivial D))
    (Mon.trivial B)).symm_apply_apply (factorCharacter a i)
  have h := congrArg Mon.Hom.hom e
  change T.map (factorAlgebraMap a b i).hom ≫ 𝟙 _ ≫ b.counit.app (𝟙_ B) ≫ 𝟙 _ = _ at h
  rwa [Category.id_comp,Category.comp_id] at h

/-- An algebra map is specified by its mate under the adjunction. -/
theorem factorAlgebraMap_eq_iff (f : R.mapMon.obj (Mon.trivial D) ⟶ S.mapMon.obj (Mon.trivial B)) :
    factorAlgebraMap a b i = f ↔
      (factorCharacter a i).hom = T.map f.hom ≫ b.counit.app (𝟙_ B) := by
  have ext : ∀ x y : T.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ⟶ Mon.trivial B,
      x = y ↔ x.hom = y.hom := fun _ _ => ⟨fun h => congrArg Mon.Hom.hom h,Mon.Hom.ext⟩
  rw [factorAlgebraMap,← Equiv.eq_symm_apply,ext]
  change _ = T.map f.hom ≫ 𝟙 _ ≫ b.counit.app (𝟙_ B) ≫ 𝟙 _ ↔ _
  rw [Category.id_comp,Category.comp_id]

@[simp] theorem factorAlgebraMap_id :
    factorAlgebraMap a a F.rightUnitor = 𝟙 _ := by
  rw [factorAlgebraMap_eq_iff,factorCharacter_hom]
  change 𝟙 _ ≫ a.counit.app (𝟙_ D) ≫ inv (𝟙 _) =
    F.map (𝟙 _) ≫ a.counit.app (𝟙_ D)
  simp

/-- Pasting two triangles, with the standard associator on functors. -/
def factorComposite : F ⋙ U ⋙ V ≅ Q :=
  (Functor.associator F U V).symm ≪≫ Functor.isoWhiskerRight i V ≪≫ j

instance factorComposite_monoidal : (factorComposite i j).hom.IsMonoidal := by
  simp only [factorComposite,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom]
  infer_instance

@[simp] theorem factorComposite_inv_app {A B D E : Type*}
    [Category* A] [Category* B] [Category* D] [Category* E]
    {F : A ⥤ D} {T : A ⥤ B} {Q : A ⥤ E} {U : D ⥤ B} {V : B ⥤ E}
    (i : F ⋙ U ≅ T) (j : T ⋙ V ≅ Q) (X : A) :
    (factorComposite i j).inv.app X = j.inv.app X ≫ V.map (i.inv.app X) := by
  change (_ ≫ _) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

/-- Evaluating through the first algebra map gives the character of
the pasted triangle. -/
theorem factorCharacter_comp :
    Q.map (factorAlgebraMap a b i).hom ≫ (factorCharacter b j).hom =
      (factorCharacter a (factorComposite i j)).hom := by
  have h : inv (ε (U ⋙ V)) = V.map (inv (ε U)) ≫ inv (ε V) := by
    apply (cancel_epi (ε (U ⋙ V))).mp
    rw [IsIso.hom_inv_id,comp_ε,Category.assoc,← Category.assoc (V.map (ε U)),
      ← V.map_comp,IsIso.hom_inv_id,V.map_id,Category.id_comp,IsIso.hom_inv_id]
  rw [factorCharacter_hom,factorCharacter_hom,factorComposite_inv_app,h]
  erw [j.inv.naturality_assoc (factorAlgebraMap a b i).hom,Functor.comp_map,Functor.comp_map,
    ← Category.assoc (V.map (T.map _)),← V.map_comp,factorAlgebraMap_counit,
    factorCharacter_hom,V.map_comp,V.map_comp]
  simp only [Category.assoc]
  rfl

/-- Pasting comparison triangles composes their induced algebra maps. -/
@[simp] theorem factorAlgebraMap_comp :
    factorAlgebraMap a c (factorComposite i j) = factorAlgebraMap a b i ≫ factorAlgebraMap b c j := by
  rw [factorAlgebraMap_eq_iff,← factorCharacter_comp a b i j]
  change _ = Q.map ((factorAlgebraMap a b i).hom ≫ (factorAlgebraMap b c j).hom) ≫ _
  rw [Q.map_comp,Category.assoc,factorAlgebraMap_counit]

end CatLib.TensorFunctor
