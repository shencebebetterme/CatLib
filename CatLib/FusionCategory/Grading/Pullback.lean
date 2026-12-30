/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 10:48:33 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.Grading.TensorRelation

/-! # Pulling a grading back along a functor with homogeneous simple images -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

/-- Distinct components are orthogonal in the original category. -/
theorem hom_eq_zero_of_ne {g h : G} {X Y : C} (hx : γ.component k C g X)
    (hy : γ.component k C h Y) (ne : g ≠ h) (f : X ⟶ Y) : f = 0 := by
  apply FusionCenter.hom_ext_from_simple k
  intro i a
  rw [comp_zero]
  by_contra hn
  have ha : a ≠ 0 := fun q => hn (by rw [q,zero_comp])
  exact ne ((hx i ⟨a,ha⟩).symm.trans (hy i ⟨_,hn⟩))

/-- A simple image with a specified label lies in the corresponding
component. The source needs only zero morphisms. -/
theorem component_obj_of_label {D : Type*} [Category* D] [HasZeroMorphisms D]
    (F : D ⥤ C) (label : SimpleClass D → SimpleClass C)
    (liftIso : ∀ i : SimpleClass D, F.obj i.rep ≅ (label i).rep) (i : SimpleClass D) :
    γ.component k C (γ.degree (label i)) (F.obj i.rep) :=
  (γ.component k C _).prop_of_iso (liftIso i).symm ((γ.component_simple_rep _ _).mpr rfl)

variable {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (F : D ⥤ C) [F.Additive] [F.Faithful]

/-- It is enough to test the degree rule on the images of simples and
their pairwise products. This applies to a bimodule forgetful functor
whose tensor comparison is only an epimorphism. -/
def pullbackOfProducts (d : SimpleClass D → G)
    (h : ∀ i, γ.component k C (d i) (F.obj i.rep))
    (m : ∀ i j, γ.component k C (d i * d j) (F.obj (i.rep ⊗ j.rep))) : FusionGrading k D G where
  degree := d
  mul_degree i j l nz := by
    obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k i j l).mp nz
    by_contra ne
    apply hf
    apply F.map_eq_zero_iff.mp
    exact γ.hom_eq_zero_of_ne (h l) (m i j) ne (F.map f)

variable [F.Monoidal]

/-- Homogeneity of each simple image suffices to transport a grading,
even when the images have several nonisomorphic simple constituents. -/
def pullbackOfDegrees (d : SimpleClass D → G)
    (h : ∀ i, γ.component k C (d i) (F.obj i.rep)) : FusionGrading k D G :=
  γ.pullbackOfProducts F d h (fun i j =>
    (γ.component k C _).prop_of_iso (Functor.Monoidal.μIso F i.rep j.rep)
      (γ.tensor_support (h i) (h j)))

variable (label : SimpleClass D → SimpleClass C)
    (liftIso : ∀ i : SimpleClass D, F.obj i.rep ≅ (label i).rep)

/-- A tensor functor taking simple objects to labelled simples pulls back any
grading, even when its map on simple classes is many-to-one. -/
def pullback : FusionGrading k D G :=
  γ.pullbackOfDegrees F (fun i => γ.degree (label i)) (γ.component_obj_of_label F label liftIso)

end CatLib.FusionGrading
