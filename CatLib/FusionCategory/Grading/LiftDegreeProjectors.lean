/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:27:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.Grading.BimoduleProjector
public import CatLib.FusionCategory.Pointed.DiagonalQuotient
public import CatLib.TensorCategory.Extension.Homogeneous

/-!
# Pulling a grading back along a tensor functor

A faithful additive tensor functor pulls back a grading whenever the
homogeneous projections lift. A simple object then has homogeneous
image, even if the image is far from simple. Dominance ensures that the
two gradings have identical support.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [Category* D] [FusionCategory k D] (γ : FusionGrading k C G)
    (F : D ⥤ C) [F.Faithful] [F.Additive]

/-- Every homogeneous projection on a carrier is in the image on endomorphisms. -/
def LiftsDegrees : Prop :=
  ∀ (g : G) (X : D), ∃ p : X ⟶ X, F.map p = (γ.degreeProjector g).app (F.obj X)

variable {γ F} (l : γ.LiftsDegrees F)

include l in
/-- A simple object has homogeneous image, of a unique degree. -/
theorem LiftsDegrees.homogeneous (X : D) [Simple X] : ∃! g, γ.component k C g (F.obj X) := by
  obtain ⟨i,f,nf⟩ : ∃ (i : SimpleClass C) (f : i.rep ⟶ F.obj X), f ≠ 0 := by
    by_contra! h
    apply id_nonzero X
    apply F.map_injective
    exact hom_ext_from_simple k (fun i f => by simp [h i f])
  let g := γ.degree i
  obtain ⟨p,hp⟩ := l g X
  have fixed : f ≫ F.map p = f := by
    rw [hp]
    simpa [g] using comp_simpleSupportProjector (k := k) (fun j => γ.degree j = g) i f
  have nz : p ≠ 0 := fun z => nf (by simpa [z] using fixed.symm)
  let := isIso_of_hom_simple nz
  have one : p = 𝟙 X := by
    apply (cancel_epi p).mp
    rw [Category.comp_id]
    apply F.map_injective
    rw [Functor.map_comp, hp]
    exact NatTrans.congr_app (simpleSupportProjector_idempotent (k := k) (fun i => γ.degree i = g)) _
  rw [one, F.map_id] at hp
  refine ⟨g, ?_, fun d hd => (hd i ⟨f,nf⟩).symm⟩
  rintro j ⟨v,nv⟩
  by_contra ne
  have q := comp_simpleSupportProjector (k := k) (fun j => γ.degree j = g) j v
  change v ≫ (γ.degreeProjector g).app (F.obj X) = _ at q
  exact nv (by simpa [← hp,ne] using q)

variable [Fintype (SimpleClass D)] [F.Monoidal]

namespace LiftsDegrees

/-- The pulled back grading. -/
def grading : FusionGrading k D G where
  degree i := (l.homogeneous i.rep).exists.choose
  mul_degree i j m nz := by
    obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k i j m).mp nz
    by_contra ne
    apply hf
    apply F.map_eq_zero_iff.mp
    exact γ.hom_eq_zero_of_ne (l.homogeneous m.rep).exists.choose_spec
      ((γ.component k C _).prop_of_iso (Functor.Monoidal.μIso F i.rep j.rep)
        (γ.tensor_support (l.homogeneous i.rep).exists.choose_spec
          (l.homogeneous j.rep).exists.choose_spec)) ne (F.map f)

theorem rep (i : SimpleClass D) : γ.component k C (l.grading.degree i) (F.obj i.rep) :=
  (l.homogeneous i.rep).exists.choose_spec

/-- The grading is computed on the entire image object. -/
theorem component (g : G) (X : D) :
    l.grading.component k D g X ↔ γ.component k C g (F.obj X) := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := l g X
    have one : p = 𝟙 X := by
      apply hom_ext_from_simple k
      intro i f
      by_cases z : f = 0
      · simp [z]
      have di := h i ⟨f,z⟩
      apply F.map_injective
      rw [Category.comp_id, Functor.map_comp, hp]
      change F.map f ≫ (γ.degreeProjector g).app (F.obj X) = _
      refine ((γ.degreeProjector g).naturality (F.map f)).trans ?_
      change (γ.degreeProjector g).app (F.obj i.rep) ≫ F.map f = _
      erw [γ.degreeProjector_of_component (l.rep i), ite_eq_left di, Category.id_comp]
    rw [one, F.map_id] at hp
    rintro j ⟨v,nv⟩
    by_contra ne
    have q := comp_simpleSupportProjector (k := k) (fun j => γ.degree j = g) j v
    change v ≫ (γ.degreeProjector g).app (F.obj X) = _ at q
    exact nv (by simpa [← hp, ne] using q)
  · rintro h i ⟨f,hf⟩
    by_contra ne
    exact hf (F.map_eq_zero_iff.mp (γ.hom_eq_zero_of_ne (l.rep i) h ne (F.map f)))

/-- Dominance makes every original degree visible. -/
theorem support (dom : IsDominant F) : Set.range l.grading.degree = Set.range γ.degree := by
  ext g
  constructor
  · rintro ⟨i,rfl⟩
    by_contra missing
    apply id_nonzero i.rep
    apply F.map_injective
    apply hom_ext_from_simple k
    intro j f
    have z : f = 0 := by
      by_contra nf
      exact missing ⟨j,l.rep i j ⟨f,nf⟩⟩
    simp [z]
  · rintro ⟨j,rfl⟩
    obtain ⟨i,⟨r⟩⟩ := IsDominant.exists_simple_retract_of_semisimple
      (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k)) F dom j.rep
    exact ⟨i,(l.rep i j ⟨r.i, fun z => id_nonzero _ (by rw [← r.retract,z,zero_comp])⟩).symm⟩

theorem faithful (dom : IsDominant F) (hf : γ.IsFaithful) : l.grading.IsFaithful :=
  fun g => show g ∈ Set.range l.grading.degree by rw [l.support dom]; exact hf g

end LiftsDegrees
end CatLib.FusionGrading
