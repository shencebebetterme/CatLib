/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:30:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Relations
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels


/-! # Testing and transporting cokernel relations
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {X : Type u} [SmallCategory X] [Preadditive X]
  {E : Type v} [Category.{u} E] [Preadditive E] {D : Type w} [Category.{u} D] [Preadditive D]

variable {I : Type u} {r : I → Relation X}

section

variable {A B Q : E} {f : A ⟶ B} {p : B ⟶ Q}

def Coker (f : A ⟶ B) (p : B ⟶ Q) : Prop :=
  ∀ (Z : E) (a : B ⟶ Z), f ≫ a = 0 → ∃! b : Q ⟶ Z, p ≫ b = a

def Coker.isColimit (h : Coker f p) (w : f ≫ p = 0) :
    IsColimit (CokernelCofork.ofπ p w) :=
  CokernelCofork.IsColimit.ofπ p w (fun a ha => (h _ a ha).choose)
    (fun a ha => (h _ a ha).choose_spec.1) (fun a ha => (h _ a ha).choose_spec.2)

theorem Coker.ofIsColimit (w : f ≫ p = 0) (h : IsColimit (CokernelCofork.ofπ p w)) :
    Coker f p := by
  intro Z a ha
  obtain ⟨b,hb⟩ := CokernelCofork.IsColimit.desc' h a ha
  exact ⟨b,hb,fun c hc => Cofork.IsColimit.hom_ext h (hc.trans hb.symm)⟩

theorem Coker.map (h : Coker f p) (w : f ≫ p = 0)
    (G : E ⥤ D) [G.PreservesZeroMorphisms] [PreservesFiniteColimits G] :
    Coker (G.map f) (G.map p) :=
  .ofIsColimit (by rw [← G.map_comp,w,G.map_zero])
    (CokernelCofork.mapIsColimit _ (h.isColimit w) G)

end

theorem Respects.comp {H : X ⥤ E} [H.PreservesZeroMorphisms] (h : Respects r H)
    (G : E ⥤ D) [G.PreservesZeroMorphisms] [PreservesFiniteColimits G] :
    Respects r (H ⋙ G) := fun i =>
  Coker.map (h i) (by rw [← H.map_comp,(r i).w,H.map_zero]) G

variable [HasFiniteColimits E] [HasFiniteColimits D]
  (G : E ⥤ D) [G.PreservesZeroMorphisms]

/-- For a functor preserving zero morphisms it suffices to check a
chosen cokernel of each arrow. -/
theorem preserves_iff :
    PreservesFiniteColimits G ↔ ∀ {A B : E} (f : A ⟶ B),
      Coker (G.map f) (G.map (cokernel.π f)) := by
  constructor
  · intro h A B f
    exact Coker.map (Coker.ofIsColimit (cokernel.condition f) (cokernelIsCokernel f)) (cokernel.condition f) G
  · intro h
    have : HasZeroObject E := hasZeroObject_of_hasInitial_object
    have : HasZeroObject D := hasZeroObject_of_hasInitial_object
    have : HasBinaryBiproducts E := HasBinaryBiproducts.of_hasBinaryCoproducts
    have {A B : E} (f : A ⟶ B) : PreservesColimit (parallelPair f 0) G := by
      apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
      exact (isColimitMapCoconeCoforkEquiv' G (cokernel.condition f)).symm
        ((h f).isColimit _)
    exact Functor.preservesFiniteColimits_of_preservesCokernels G

end CatLib.Kelly.Sketch
