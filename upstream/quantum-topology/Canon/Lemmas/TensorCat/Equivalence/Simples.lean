/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Classes of simple objects, rank and fusion multiplicities under equivalences.
-/
public import Canon.Lemmas.CategoryTheory.MonoidalDual
public import Canon.Lemmas.TensorCat.Equivalence.Tensor
public import Canon.Lemmas.TensorCat.SimpleClassDual

@[expose] public section
/-! # Simple classes, rank and fusion multiplicities under an equivalence -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Classes

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- The map `[X] ↦ [F X]` induced by an equivalence of categories on the isomorphism
classes of simple objects. -/
def SimpleClass.map (F : C ⥤ D) [F.IsEquivalence] : SimpleClass C → SimpleClass D :=
  Quotient.map (fun X : {X : C // Simple X} =>
      (⟨F.obj X.1, @simple_obj C _ _ D _ _ F _ X.1 X.2⟩ : {Y : D // Simple Y}))
    (fun _ _ ⟨f⟩ => ⟨F.mapIso f⟩)

/-- The induced map sends the class of a simple object `X` to the class of `F X`. -/
theorem SimpleClass.map_mk (F : C ⥤ D) [F.IsEquivalence] (X : C) [Simple X] :
    SimpleClass.map F (SimpleClass.mk X) = @SimpleClass.mk D _ _ (F.obj X) (simple_obj F X) :=
  rfl

/-- The induced map sends the class of a simple object `X` to the class of any simple
object isomorphic to `F X`. -/
theorem SimpleClass.map_mk_eq (F : C ⥤ D) [F.IsEquivalence] (X : C) [Simple X] (Y : D)
    [Simple Y] (f : F.obj X ≅ Y) : SimpleClass.map F (SimpleClass.mk X) = SimpleClass.mk Y :=
  Quotient.sound (a := (⟨F.obj X, simple_obj F X⟩ : {Y : D // Simple Y}))
    (b := ⟨Y, inferInstance⟩) ⟨f⟩

/-- The chosen representative of the image of a class is isomorphic to the image of the
chosen representative of the class. -/
theorem SimpleClass.nonempty_out_map_iso (F : C ⥤ D) [F.IsEquivalence] (a : SimpleClass C) :
    Nonempty ((SimpleClass.map F a).out ≅ F.obj a.out) := by
  have h := @SimpleClass.nonempty_out_mk_iso D _ _ (F.obj a.out) (simple_obj F a.out)
  rwa [← SimpleClass.map_mk F a.out, SimpleClass.mk_out] at h

/-- An equivalence of categories induces a bijection between the isomorphism classes of
simple objects. -/
def SimpleClass.equivOfEquivalence (e : C ≌ D) : SimpleClass C ≃ SimpleClass D where
  toFun := SimpleClass.map e.functor
  invFun := SimpleClass.map e.inverse
  left_inv a := by
    obtain ⟨X, hX, rfl⟩ := a.exists_rep
    rw [SimpleClass.map_mk]
    exact @SimpleClass.map_mk_eq D _ _ C _ _ e.inverse _ (e.functor.obj X)
      (simple_obj e.functor X) X hX (e.unitIso.app X).symm
  right_inv b := by
    obtain ⟨Y, hY, rfl⟩ := b.exists_rep
    rw [SimpleClass.map_mk]
    exact @SimpleClass.map_mk_eq C _ _ D _ _ e.functor _ (e.inverse.obj Y)
      (simple_obj e.inverse Y) Y hY (e.counitIso.app Y)

end Classes

section Fusion

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A fully faithful linear functor preserves the dimensions of the morphism spaces. -/
theorem finrank_hom_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (X Y : C) : Module.finrank k (F.obj X ⟶ F.obj Y) = Module.finrank k (X ⟶ Y) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k (X := X) (Y := Y))
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

variable [MonoidalCategory C] [MonoidalCategory D]

end Fusion

end TensorCat
