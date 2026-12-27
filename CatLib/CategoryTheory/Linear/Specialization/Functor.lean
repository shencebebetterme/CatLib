/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:07:14 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Specialization.Tensorator
public import CatLib.CategoryTheory.Semisimple.FamilyEquivalence
public import CatLib.CategoryTheory.Linear.FiniteSemisimple
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Specialization of braided functors

A linear braided functor between scalar extensions induces a linear braided
functor over the algebraically closed ground field. It induces the same
assignment on simple representatives. The underlying comparison is additive,
since specializing a system of tensorators need not preserve its gauge class.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory Limits CategoryTheory.Semisimple TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
variable {K L C D : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    [Category.{v} C] [Preadditive C] [Linear K C] [h : Linear.IsFiniteSemisimple K C]
    [Category.{v} D] [Preadditive D] [Linear K D] [HasFiniteBiproducts D]

attribute [local instance] matCompletionLinear ScalarExtension.linear
local notation "I" => of K L C
local notation "J" => of K L D

/-- Prescribe arbitrary values on the simple representatives, with no
faithfulness or generation hypotheses on the target. -/
theorem exists_functor_of_simple_images (K : Type*) [Field K] [IsAlgClosed K]
    [Linear K C] [h : Linear.IsFiniteSemisimple K C] [Linear K D]
    (Y : SimpleClass C → D) :
    ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear K), ∀ i, Nonempty (F.obj i.rep ≅ Y i) := by
  let X := @SimpleClass.rep C _ _
  have o : HomOrthogonal X := by
    intro i j ne
    have z (f : i.rep ⟶ j.rep) : f = 0 := by
      by_contra hf
      have := HasSchurDecomposition.isIso_of_ne_zero inferInstance inferInstance hf
      exact ne (SimpleClass.eq_of_iso (asIso f))
    exact ⟨fun f g => (z f).trans (z g).symm⟩
  have s : ∀ i, Function.Bijective (algebraMap K (End (X i))) := by
    intro i
    have := h.finiteDimensional_hom (X i) (X i)
    have : Module.Finite K (End (X i)) := Module.Finite.equiv (End.linearEquiv (R := K)).symm
    exact bijective_algebraMap_end_of_simple K (X i)
  let P := inducedFunctor X
  let Q := familyFunctor o s Y
  have he := matLift_isEquivalence P (fun Z => by
    obtain ⟨d⟩ := SimpleClass.nonempty_decomposition Z
    obtain ⟨b,hb,hb'⟩ := d.exists_bicone
    exact ⟨d.n,d.idx,b,hb',⟨eqToIso hb⟩⟩)
  let e := (matLift P).asEquivalence
  let : e.functor.Additive := inferInstanceAs (matLift P).Additive
  let : e.functor.Linear K := inferInstanceAs ((matLift P).Linear K)
  let : e.inverse.Additive := e.inverse_additive
  let F := e.inverse ⋙ matLift Q
  let t : P ⋙ F ≅ Q := Functor.isoWhiskerRight (embeddingMatLiftIso P).symm F ≪≫
    Functor.isoWhiskerLeft (Mat_.embedding _) (Functor.isoWhiskerRight e.unitIso.symm (matLift Q)) ≪≫
    embeddingMatLiftIso Q
  exact ⟨F,inferInstance,inferInstance,fun i => ⟨t.app i⟩⟩

variable (G : ScalarExtension K L C ⥤ ScalarExtension K L D) [G.Additive] [G.Linear L]

/-- Lift the underlying linear functor by prescribing the images of simples. -/
theorem exists_linear_form :
    ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear K), Nonempty (I ⋙ G ≅ F ⋙ J) := by
  obtain ⟨F,a,l,t⟩ := exists_functor_of_simple_images K
    (fun i : SimpleClass C => (G.obj ((I).obj i.rep)).right)
  let e (i : SimpleClass C) : (F ⋙ J).obj i.rep ≅ (I ⋙ G).obj i.rep := (J).mapIso (t i).some
  refine ⟨F,a,l,?_⟩
  suffices p : ∀ {i j : SimpleClass C} (f : i.rep ⟶ j.rep),
      (F ⋙ J).map f ≫ (e j).hom = (e i).hom ≫ (I ⋙ G).map f by
    obtain ⟨u,_⟩ := exists_natIso_of_additive SimpleClass.nonempty_decomposition
      (F ⋙ J) (I ⋙ G) e p
    exact ⟨u.symm⟩
  intro i j f
  by_cases z : f = 0
  · rw [z,Functor.map_zero,Functor.map_zero,zero_comp,comp_zero]
  let := HasSchurDecomposition.isIso_of_ne_zero inferInstance inferInstance z
  have eq := SimpleClass.eq_of_iso (asIso f)
  subst j
  obtain ⟨r,rfl⟩ := h.end_eq_smul_id f
  simp only [Functor.comp_map,F.map_smul,of_smul,G.map_smul,CategoryTheory.Functor.map_id,Linear.smul_comp,
    Linear.comp_smul]
  erw [Category.id_comp,Category.comp_id]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] [BraidedCategory C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear K D] [BraidedCategory D]
    [G.Braided]

theorem exists_braided_form :
    ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear K) (_ : F.Braided),
      Nonempty (I ⋙ G ≅ F ⋙ J) := by
  obtain ⟨F,a,l,⟨e⟩⟩ := exists_linear_form G
  let := Functor.Monoidal.transport e
  let := Functor.Monoidal.natTransIsMonoidal_of_transport e
  let : (F ⋙ J).Braided := { toMonoidal := Functor.Monoidal.transport e,
                              braided := (Functor.LaxBraided.ofNatIso e).braided }
  let := Linear.IsFiniteSemisimple.finite_simpleClasses K (C:=C)
  obtain ⟨b⟩ := nonempty_braided K L F
  exact ⟨F,a,l,b,⟨e⟩⟩

end CatLib.ScalarExtension
