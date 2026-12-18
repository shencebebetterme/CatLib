/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:12:55 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Trivial
public import CatLib.CategoryTheory.Abelian.Subquotients

/-! # Normal functors and exact sequences of tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [Abelian C] [Abelian D] [MonoidalCategory D]

/-- The kernel in the sense of Bruguières and Natale. -/
def tensorKernel (F : C ⥤ D) : ObjectProperty C := fun X => IsSumOfTensorUnits (F.obj X)

/-- The largest trivial subobject of every image comes from the source.
The factorization condition on maps out of the unit tests maximality. -/
def IsNormalTensorFunctor (F : C ⥤ D) : Prop :=
  ∀ X, ∃ (A : C) (i : A ⟶ X), Mono i ∧ Mono (F.map i) ∧ tensorKernel F A ∧
    ∀ f : 𝟙_ D ⟶ F.obj X, ∃ g, g ≫ F.map i = f

/-- Dominance by subobjects, as required in Definition 2.2. -/
def DominantBySubobjects (F : C ⥤ D) : Prop := ∀ Y, ∃ X, ∃ i : Y ⟶ F.obj X, Mono i

omit [Abelian C] [Abelian D] [MonoidalCategory D] in
theorem DominantBySubobjects.dominant {F : C ⥤ D} (h : DominantBySubobjects F) :
    IsDominant F := by
  intro Y
  obtain ⟨X,i,m⟩ := h Y
  exact ⟨X,Y,i,𝟙 _,m,inferInstance⟩

/-- Exactness of a pair of tensor functors, with the equivalence onto the
kernel expressed by full faithfulness and equality of object properties. -/
structure TensorExactSequence (i : B ⥤ C) (F : C ⥤ D) : Prop where
  normal : IsNormalTensorFunctor F
  dominant : DominantBySubobjects F
  full : i.Full
  faithful : i.Faithful
  kernel : ∀ X, i.essImage X ↔ tensorKernel F X

end

namespace IsNormalTensorFunctor
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}

/-- If the trivial part lifts, then the universal map from the unit factors
through it. Transposing back gives a section of its inclusion. -/
theorem trivial_left {L : D ⥤ C} (h : IsNormalTensorFunctor F) (a : L ⊣ F) :
    tensorKernel F (L.obj (𝟙_ D)) := by
  obtain ⟨A,i,_,_,t,lift⟩ := h (L.obj (𝟙_ D))
  obtain ⟨g,e⟩ := lift (a.homEquiv _ _ (𝟙 _))
  have eq : (a.homEquiv _ _).symm g ≫ i = 𝟙 _ := by
    apply (a.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,e]
  let := epi_of_epi_fac eq
  let := isIso_of_mono_of_epi i
  exact IsSumOfTensorUnits.iso t (F.mapIso (asIso i))

include k in
/-- The image of evaluation from copies of P contains all maps from P. -/
theorem exists_trace (P X : C) :
    ∃ (A : C) (i : A ⟶ X) (n : ℕ) (p : (⨁ fun _ : Fin n => P) ⟶ A),
      Mono i ∧ Epi p ∧ ∀ f : P ⟶ X, ∃ g, g ≫ i = f := by
  classical
  let b := Module.finBasis k (P ⟶ X)
  let V (_ : Fin (Module.finrank k (P ⟶ X))) := P
  let d : (⨁ V) ⟶ X := biproduct.desc b
  refine ⟨_, image.ι d, _, factorThruImage d, inferInstance, inferInstance, fun f =>
    ⟨(∑ j, b.repr f j • biproduct.ι V j) ≫ factorThruImage d, ?_⟩⟩
  rw [Category.assoc, image.fac, Preadditive.sum_comp]
  simpa only [Linear.smul_comp, d, biproduct.ι_desc] using b.sum_repr f

include k in
/-- Proposition 2.5. Evaluation at the free object on the unit constructs
the desired subobject without assuming semisimplicity. -/
theorem iff_left [F.Additive] [F.PreservesEpimorphisms] {L : D ⥤ C} (a : L ⊣ F) :
    IsNormalTensorFunctor F ↔ tensorKernel F (L.obj (𝟙_ D)) := by
  refine ⟨fun h => h.trivial_left k a, fun t X => ?_⟩
  obtain ⟨A,i,n,p,mi,ep,lift⟩ := exists_trace k (L.obj (𝟙_ D)) X
  let := a.isRightAdjoint
  refine ⟨A,i,mi,inferInstance,?_,fun f => ?_⟩
  · have h : IsSumOfTensorUnits (F.obj (⨁ fun _ : Fin n => L.obj (𝟙_ D))) :=
      (IsSumOfTensorUnits.sum (V := fun _ : Fin n => F.obj (L.obj (𝟙_ D))) (fun _ => t)).iso
        (F.mapBiproduct _).symm
    exact h.quotient k (F.map p)
  obtain ⟨g,e⟩ := lift ((a.homEquiv _ _).symm f)
  exact ⟨a.homEquiv _ _ g, by rw [← Adjunction.homEquiv_naturality_right, e, Equiv.apply_symm_apply]⟩

end IsNormalTensorFunctor
end CatLib
