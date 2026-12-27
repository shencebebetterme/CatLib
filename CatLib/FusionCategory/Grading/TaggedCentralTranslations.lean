/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TaggedRealization
public import CatLib.FusionCategory.Grading.NeutralCrossing
public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import CatLib.TensorCategory.Module.CentralTranslations

/-! # Central translations on homogeneous generators

A full family of central objects which covers the neutral component
gives a central inclusion of that component into the whole sum completion.
Fullness imposes naturality in the neutral object and forces the tensor law.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u

variable {I : Type*}

theorem FullTensorFamily.comm {J : Type*} [Category* J] [MonoidalCategory J]
    {T : I → Center J} (p : FullTensorFamily (Center.forget J) T)
    {X Y : Center J} {i j : I} (x : T i ≅ X) (y : T j ≅ Y) (f : X.1 ⟶ Y.1) (M : J) :
    f ▷ M ≫ (Y.2.β M).hom = (X.2.β M).hom ≫ M ◁ f := by
  obtain ⟨a,ha⟩ := p.lift x y f
  rw [← ha]
  exact a.comm M

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

namespace FusionGrading
open TensorIdentityAut

/-- A full tensor family on the tagged objects covering the neutral tags
gives crossings on all homogeneous test objects. -/
theorem neutralCrossing_compatible {T : I → Center γ.Homogeneous}
    (p : FullTensorFamily (Center.forget _) T)
    (cover : ∀ X : γ.Component 1, ∃ i, Nonempty ((T i).1 ≅ γ.neutralTags.obj X)) :
    ∃ b : γ.NeutralCrossing, ∀ i (q : γ.component k C 1 (γ.homogeneousInclusion.obj (T i).1))
      (Y : γ.Homogeneous), ((b.half ⟨_,q⟩).β (γ.homogeneousInclusion.obj Y)).hom =
        γ.homogeneousInclusion.map (((T i).2.β Y).hom) := by
  choose i e using cover
  let Z (X : γ.Component 1) : Center γ.Homogeneous :=
    ⟨γ.neutralTags.obj X,transportHalfBraiding (T (i X)).2 (e X).some⟩
  let r (X : γ.Component 1) : T (i X) ≅ Z X := transportCenterIso _ (e X).some
  let J := γ.homogeneousInclusion
  refine ⟨{
    iso := fun X {g M} m => J.mapIso ((Z X).2.β ⟨g,M,m⟩)
    natural := ?_
    charge := ?_
    pair := ?_
    tensor := ?_ }, ?_⟩
  · intro X g M N m n f
    exact congrArg J.map ((Z X).2.naturality
      (U := ⟨g,M,m⟩) (U' := ⟨g,N,n⟩) (InducedCategory.homMk f))
  · intro X Y f g M m
    exact congrArg J.map (p.comm (r X) (r Y) (γ.neutralTags.map f) ⟨g,M,m⟩)
  · intro X g l M N m n
    exact Iso.ext (congrArg J.map ((Z X).2.monoidal ⟨g,M,m⟩ ⟨l,N,n⟩))
  · intro X Y g M m
    obtain ⟨a,⟨q⟩⟩ := p.tensor (i X) (i Y)
    let w : T a ≅ Z X ⊗ Z Y := q.symm ≪≫ (r X ⊗ᵢ r Y)
    have h := p.comm w (r (X ⊗ Y)) (InducedCategory.homMk (𝟙 (X.obj ⊗ Y.obj))) ⟨g,M,m⟩
    have t := congrArg J.map h
    change 𝟙 _ ▷ M ≫ _ = _ ≫ M ◁ 𝟙 _ at t
    rw [id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id] at t
    exact Iso.ext t

  · rintro a q ⟨g,M,m⟩
    let W : γ.Component 1 := ⟨J.obj (T a).1,q⟩
    have u := p.comm (Iso.refl (T a)) (r W) (InducedCategory.homMk (𝟙 (J.obj (T a).1))) ⟨g,M,m⟩
    have t := congrArg J.map u
    change 𝟙 _ ▷ M ≫ _ = _ ≫ M ◁ 𝟙 _ at t
    rw [id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id] at t
    refine (congrArg Iso.hom (NeutralCrossing.homogeneous _ W m)).trans ?_
    exact t

theorem neutralCrossing_of_family {T : I → Center γ.Homogeneous}
    (p : FullTensorFamily (Center.forget _) T)
    (cover : ∀ X : γ.Component 1, ∃ i, Nonempty ((T i).1 ≅ γ.neutralTags.obj X)) :
    Nonempty γ.NeutralCrossing := ⟨(γ.neutralCrossing_compatible p cover).choose⟩

end FusionGrading

namespace HomogeneousSystem.Realization
variable [Finite G] {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
    [MonoidalCategory H] [MonoidalPreadditive H] [MonoidalLinear k H]
    {S : HomogeneousSystem k G H} {γ : FusionGrading k C G} (r : S.Realization γ)

include r in
/-- Transport central translations of the homogeneous system to a realization.
Only evaluation on the unit and closure under composition are needed. -/
theorem neutralCrossing (T : I → BimoduleFunctor H H H H)
    (full : ∀ (i j : I) (f : (T i).toFunctor.obj (𝟙_ H) ⟶ (T j).toFunctor.obj (𝟙_ H)),
      ∃ g : T i ⟶ T j, g.hom.app (𝟙_ H) = f)
    (mul : ∀ i j, ∃ l, Nonempty ((T j).comp (T i) ≅ T l))
    (cover : ∀ X : H, S.degree X = 1 → ∃ i, Nonempty ((T i).toFunctor.obj (𝟙_ H) ≅ X)) :
    Nonempty γ.NeutralCrossing := by
  let : r.tags.IsEquivalence := r.tagEquivalence.isEquivalence_functor
  apply γ.neutralCrossing_of_family ((BimoduleFunctor.fullTensorFamily T full mul).central_map r.tags)
  intro Y
  obtain ⟨X,hX,⟨e⟩⟩ := r.exists_preimage (γ.neutralTags.obj Y)
  obtain ⟨i,⟨q⟩⟩ := cover X hX
  exact ⟨i,⟨r.tags.mapIso ((BimoduleFunctor.centerEvaluation H).app (mop (T i)) ≪≫ q) ≪≫ e⟩⟩

end HomogeneousSystem.Realization
end CatLib
