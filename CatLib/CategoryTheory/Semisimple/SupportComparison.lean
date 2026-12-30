/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 11:33:23 +08:00
-/
module

public import CatLib.CategoryTheory.SupportedPart
public import CatLib.CategoryTheory.Semisimple.SupportIdempotent

/-! # Splitting support projectors and preserving supported parts

In a semisimple abelian category, the maximal supported subobject is
also the universal supported quotient. An additive functor compatible
with two supports preserves these splittings naturally.
-/

@[expose] public section
noncomputable section
namespace CatLib.SupportedPart
open CategoryTheory Limits Semisimple
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (ss : ∀ X : C, IsFiniteSemisimple X) (S : Set (SimpleClass C))

/-- The image of the support projector represents the supported part. -/
def ofProjector (X : C) : SupportedPart (simpleSupport S) X := by
  let e : X ⟶ X := (supportProjector S ss).app X
  have fixed : image.ι e ≫ e = image.ι e := by
    apply (cancel_epi (factorThruImage e)).mp
    rw [← Category.assoc,image.fac]
    exact NatTrans.congr_app (supportProjector_idempotent ss S) X
  refine ⟨image e,?_,image.ι e,inferInstance,?_⟩
  · rintro i ⟨f,hf⟩
    by_contra h
    apply hf
    apply (cancel_mono (image.ι e)).mp
    rw [zero_comp,← fixed,← Category.assoc]
    exact (comp_supportProjector ss S i (f ≫ image.ι e)).trans (ite_eq_right h)
  · intro A h f
    refine ⟨f ≫ factorThruImage e,?_⟩
    rw [Category.assoc,image.fac]
    change f ≫ (supportProjector S ss).app X = _
    refine ((supportProjector S ss).naturality f).trans ?_
    rw [(supportProjector_eq_id_iff ss S _).mpr h]
    exact Category.id_comp _

variable {S} {X : C} (p : SupportedPart (simpleSupport S) X)

/-- A canonical retraction onto any choice of the supported subobject. -/
def retraction : X ⟶ p.obj :=
  factorThruImage ((supportProjector S ss).app X) ≫
    p.lift (ofProjector ss S X).supported (ofProjector ss S X).ι

theorem retraction_ι : p.retraction ss ≫ p.ι = (supportProjector S ss).app X := by
  rw [retraction,Category.assoc,lift_ι]
  exact image.fac _

@[reassoc (attr := simp)]
theorem ι_retraction : p.ι ≫ p.retraction ss = 𝟙 _ := by
  apply (cancel_mono p.ι).mp
  rw [Category.assoc,retraction_ι]
  refine ((supportProjector S ss).naturality p.ι).trans ?_
  rw [(supportProjector_eq_id_iff ss S _).mpr p.supported]
  rfl

/-- Every splitting of the supported subobject gives the same idempotent. -/
theorem section_eq_projector (π : X ⟶ p.obj) (hπ : p.ι ≫ π = 𝟙 _) :
    π ≫ p.ι = (supportProjector S ss).app X := by
  apply map_ext_simple (𝟭 C) (ss X)
  intro i f
  change f ≫ π ≫ p.ι = f ≫ _
  rw [comp_supportProjector ss S i f]
  split
  next h =>
    obtain ⟨g,rfl⟩ := p.factors ((simpleSupport.rep_iff S i).mpr h) f
    rw [Category.assoc, ← Category.assoc p.ι, hπ, Category.id_comp]
  next h =>
    have z : f ≫ π = 0 := by
      by_contra ne
      exact h (p.supported i ⟨_,ne⟩)
    rw [← Category.assoc, z, zero_comp]

theorem retraction_unique (π : X ⟶ p.obj) (hπ : p.ι ≫ π = 𝟙 _) :
    π = p.retraction ss :=
  (cancel_mono p.ι).mp ((p.section_eq_projector ss π hπ).trans (p.retraction_ι ss).symm)

theorem retraction_ι_comp {Y : C} (h : simpleSupport S Y) (f : X ⟶ Y) :
    p.retraction ss ≫ p.ι ≫ f = f := by
  rw [← Category.assoc,retraction_ι]
  refine ((supportProjector S ss).naturality f).symm.trans ?_
  rw [(supportProjector_eq_id_iff ss S _).mpr h]
  exact Category.comp_id _

section
variable (r : ∀ Y, SupportedPart (simpleSupport S) Y)
local notation "P" => simpleSupport S

/-- The retractions are natural in the ambient object. -/
def toProjection : 𝟭 C ⟶ projection r where
  app X := (r X).retraction ss
  naturality X Y f := by
    apply (cancel_mono (r Y).ι).mp
    change (f ≫ (r Y).retraction ss) ≫ _ =
      ((r X).retraction ss ≫ (projection r).map f) ≫ _
    rw [Category.assoc,retraction_ι,Category.assoc,projection_map_ι,
      ← Category.assoc ((r X).retraction ss),retraction_ι]
    exact (supportProjector S ss).naturality f

/-- A supported part represents maps to supported objects as well. -/
def targetHomEquiv (X : C) (Y : (P).FullSubcategory) :
    ((coreflector r).obj X ⟶ Y) ≃ (X ⟶ (P).ι.obj Y) where
  toFun f := (r X).retraction ss ≫ f.hom
  invFun f := (P).homMk ((r X).ι ≫ f)
  left_inv f := by
    apply (P).fullyFaithfulι.map_injective
    change (r X).ι ≫ (r X).retraction ss ≫ f.hom = f.hom
    simp
  right_inv f := (r X).retraction_ι_comp ss Y.property f

/-- The coreflector is simultaneously left adjoint to the same inclusion. -/
def leftAdjunction : coreflector r ⊣ (P).ι :=
  Adjunction.mkOfHomEquiv {
    homEquiv := targetHomEquiv ss r
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply (P).fullyFaithfulι.map_injective
      change (r X').ι ≫ f ≫ g = (projection r).map f ≫ (r X).ι ≫ g
      rw [projection_map_ι_assoc]
    homEquiv_naturality_right := fun f g => (Category.assoc _ f.hom g.hom).symm
  }
end

variable (tt : ∀ Y : D, IsFiniteSemisimple Y) {T : Set (SimpleClass D)}
    (F : C ⥤ D)
    (h : ∀ X, (supportProjector T tt).app (F.obj X) = F.map ((supportProjector S ss).app X))

/-- An additive functor commuting with the idempotents carries the
universal supported subobject to the universal supported subobject. -/
def mapPart : SupportedPart (simpleSupport T) (F.obj X) where
  obj := F.obj p.obj
  supported := (supportProjector_eq_id_iff tt T _).mp (by
    rw [h,(supportProjector_eq_id_iff ss S _).mpr p.supported]
    exact F.map_id _)
  ι := F.map p.ι
  mono := by
    have t : F.map p.ι ≫ F.map (p.retraction ss) = 𝟙 _ := by
      rw [← F.map_comp,ι_retraction,F.map_id]
    exact mono_of_mono_fac t
  factors {A} ha f := by
    refine ⟨f ≫ F.map (p.retraction ss),?_⟩
    rw [Category.assoc,← F.map_comp,retraction_ι,← h]
    refine ((supportProjector T tt).naturality f).trans ?_
    rw [(supportProjector_eq_id_iff tt T _).mpr ha]
    exact Category.id_comp _

/-- The canonical comparison with a chosen target supported subobject. -/
def mapIso (q : SupportedPart (simpleSupport T) (F.obj X)) : F.obj p.obj ≅ q.obj :=
  (p.mapPart ss tt F h).congr q (Iso.refl _)

@[reassoc (attr := simp)]
theorem mapIso_hom_ι (q : SupportedPart (simpleSupport T) (F.obj X)) :
    (p.mapIso ss tt F h q).hom ≫ q.ι = F.map p.ι :=
  ((p.mapPart ss tt F h).congr_hom_ι q (Iso.refl _)).trans (Category.comp_id _)

variable (r : ∀ X, SupportedPart (simpleSupport S) X)
    (s : ∀ Y, SupportedPart (simpleSupport T) Y)

/-- The comparisons intertwine the inclusions and are natural in the object. -/
def projectionIso : projection r ⋙ F ≅ F ⋙ projection s :=
  NatIso.ofComponents (fun X => (r X).mapIso ss tt F h (s (F.obj X))) (by
    intro X Y f
    apply (cancel_mono (s (F.obj Y)).ι).mp
    change (F.map ((projection r).map f) ≫ ((r Y).mapIso ss tt F h _).hom) ≫ _ =
      (((r X).mapIso ss tt F h _).hom ≫ (projection s).map (F.map f)) ≫ _
    rw [Category.assoc,mapIso_hom_ι,← F.map_comp,projection_map_ι,F.map_comp,
      Category.assoc,projection_map_ι,mapIso_hom_ι_assoc])

@[reassoc (attr := simp)]
theorem projectionIso_hom_app_ι (X : C) :
    (projectionIso ss tt F h r s).hom.app X ≫ (s (F.obj X)).ι = F.map (r X).ι :=
  (r X).mapIso_hom_ι ss tt F h _

/-- The inclusion equation determines the entire comparison. -/
theorem projectionIso_unique (e : projection r ⋙ F ≅ F ⋙ projection s)
    (he : ∀ X, e.hom.app X ≫ (s (F.obj X)).ι = F.map (r X).ι) :
    e = projectionIso ss tt F h r s := by
  apply Iso.ext
  ext X
  exact (cancel_mono (s (F.obj X)).ι).mp
    ((he X).trans (projectionIso_hom_app_ι ss tt F h r s X).symm)

/-- Any comparison that preserves the inclusions identifies the two projectors. -/
theorem map_projector_of_projectionIso (e : projection r ⋙ F ≅ F ⋙ projection s)
    (he : ∀ X, e.hom.app X ≫ (s (F.obj X)).ι = F.map (r X).ι) (X : C) :
    (supportProjector T tt).app (F.obj X) = F.map ((supportProjector S ss).app X) := by
  have t : (s (F.obj X)).ι ≫ F.map ((r X).retraction ss) ≫ e.hom.app X = 𝟙 _ := by
    apply (cancel_epi (e.hom.app X)).mp
    rw [← Category.assoc,he,← Category.assoc,← F.map_comp,ι_retraction,F.map_id]
    exact (Category.id_comp (e.hom.app X)).trans (Category.comp_id _).symm
  refine ((s (F.obj X)).section_eq_projector tt _ t).symm.trans ?_
  rw [Category.assoc,he,← F.map_comp,retraction_ι]

include ss tt in
/-- An additive functor commutes naturally with projection to supported parts
if and only if membership agrees on the constituents of every simple image. -/
theorem exists_projectionIso_iff [F.Additive] :
    (∃ e : projection r ⋙ F ≅ F ⋙ projection s,
      ∀ X, e.hom.app X ≫ (s (F.obj X)).ι = F.map (r X).ι) ↔
      ∀ (i : SimpleClass C) (j : SimpleClass D),
        (∃ f : j.rep ⟶ F.obj i.rep, f ≠ 0) → (i ∈ S ↔ j ∈ T) := by
  rw [← map_supportProjector_iff ss S tt T F]
  exact ⟨fun ⟨e,he⟩ => map_projector_of_projectionIso ss tt F r s e he,
    fun H => ⟨projectionIso ss tt F H r s,projectionIso_hom_app_ι ss tt F H r s⟩⟩

end CatLib.SupportedPart
