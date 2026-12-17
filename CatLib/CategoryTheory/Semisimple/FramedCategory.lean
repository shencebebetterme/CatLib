/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:47:51 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FieldMatrix
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The category of objects with a simple frame over a subfield

Objects carry a decomposition whose pairing entries belong to the
chosen field. Morphisms are precisely the matrices over that field.
The faithful functor back into the ambient category is essentially
surjective and its images span all Hom spaces after extension of scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] (K : IntermediateField ℚ k)
    (C : Type*) [Category* C] [Abelian C] [Linear k C]

/-- Objects equipped with a decomposition over the given subfield. -/
structure Framed where
  obj : C
  frame : AlgebraicFrame k obj
  rational : frame.DefinedOver frame K (𝟙 _)

namespace Framed

/-- The ambient category viewed as linear over the smaller field. -/
@[instance_reducible] def restrictLinear : Linear K C where
  homModule X Y := Module.restrictScalars K k (X ⟶ Y)
  smul_comp _ _ _ a f g := Linear.smul_comp _ _ _ (a : k) f g
  comp_smul _ _ _ f a g := Linear.comp_smul _ _ _ f (a : k) g

variable {K C}
attribute [local instance] restrictLinear

/-- The vector space of matrices over `K` in a pair of frames. -/
def matrices (A B : Framed K C) : Submodule K (A.obj ⟶ B.obj) where
  carrier := {f | A.frame.DefinedOver B.frame K f}
  zero_mem' := AlgebraicFrame.definedOver_zero _ _ _
  add_mem' := fun hf hg => AlgebraicFrame.DefinedOver.add hf hg
  smul_mem' a _ hf := AlgebraicFrame.DefinedOver.smul hf a.property

instance category : Category (Framed K C) where
  Hom A B := ↥(matrices A B)
  id A := ⟨_,A.rational⟩
  comp f g := ⟨f.val ≫ g.val, AlgebraicFrame.DefinedOver.comp f.property g.property⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

instance preadditive : Preadditive (Framed K C) where
  homGroup A B := inferInstanceAs (AddCommGroup (matrices A B))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

instance linear : Linear K (Framed K C) where
  homModule A B := inferInstanceAs (Module K (matrices A B))
  smul_comp _ _ _ r _ _ := Subtype.ext (Linear.smul_comp _ _ _ (r : k) _ _)
  comp_smul _ _ _ _ r _ := Subtype.ext (Linear.comp_smul _ _ _ _ (r : k) _)

variable (K C)

/-- The comparison with the ambient category, forgetting the frame. -/
def forget : Framed K C ⥤ C where
  obj A := A.obj
  map f := f.val

instance : (forget K C).Faithful where
  map_injective h := Subtype.ext h

instance : (forget K C).Additive where
  map_add := rfl

instance : (forget K C).Linear K where
  map_smul _ _ := rfl

/-- A simple representative with its one-dimensional frame. -/
def simple (i : SimpleClass C) : Framed K C :=
  ⟨i.rep, AlgebraicFrame.simple k i, AlgebraicFrame.simple_id K i⟩

variable {C}
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A split decomposition has Kronecker pairings, hence already works
over every intermediate field. -/
theorem exists_obj (X : C) (h : IsFiniteSemisimple X) :
    ∃ A : Framed K C, A.obj = X := by
  obtain ⟨n,v,⟨e⟩⟩ := h.exists_rep_decomposition
  let V (i : Fin n) := (v i).rep
  let A : AlgebraicFrame k X := {
    index := Fin n
    label := v
    ι i := biproduct.ι V i ≫ e.inv
    π i := e.hom ≫ biproduct.π V i
    total := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
      rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]
    pairing := by
      intro i j
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      by_cases hij : i = j
      · subst j
        rw [biproduct.ι_π_self]
        exact AlgScalar.id _
      · exact Or.inl (biproduct.ι_π_ne V hij) }
  refine ⟨⟨X,A,?_⟩,rfl⟩
  intro i j
  change ScalarOver K ((biproduct.ι V i ≫ e.inv) ≫ 𝟙 X ≫ e.hom ≫ biproduct.π V j)
  rw [Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
  by_cases hij : i = j
  · subst j
    rw [biproduct.ι_π_self]
    exact ScalarOver.id _ _
  · exact Or.inl (biproduct.ι_π_ne V hij)

theorem essSurj (h : ∀ X : C, IsFiniteSemisimple X) : (forget K C).EssSurj where
  mem_essImage X := by
    obtain ⟨A,e⟩ := exists_obj K X (h X)
    exact ⟨A,⟨eqToIso e⟩⟩

end Framed
end CatLib.Semisimple
