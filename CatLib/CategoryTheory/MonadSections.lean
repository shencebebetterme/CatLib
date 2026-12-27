/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:47:04 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableMonad

/-! # Semisimple and separable monads

Bruguières and Virelizier, *Hopf monads*, Propositions 6.1 and 6.3.
No tensor structure is used.
-/

@[expose] public section
namespace CatLib.MonadAlgebras
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] {T : Monad C}

def action (M : T.Algebra) : T.free.obj M.A ⟶ M := ⟨M.a,M.assoc.symm⟩

def freeEquiv (X : C) (M : T.Algebra) : (T.free.obj X ⟶ M) ≃ (X ⟶ M.A) where
  toFun f := T.η.app X ≫ f.f
  invFun f := ⟨T.map f ≫ M.a,by simp [← M.assoc,← T.μ.naturality_assoc]⟩
  left_inv f := by
    apply T.forget.map_injective
    change T.map (T.η.app X ≫ f.f) ≫ M.a = f.f
    rw [Functor.map_comp,Category.assoc,f.h]
    exact T.right_unit_assoc X _
  right_inv f := by
    change T.η.app _ ≫ T.map f ≫ M.a = f
    exact (T.unit_naturality_assoc C f M.a).symm.trans (by rw [M.unit,Category.comp_id])

@[reassoc]
theorem action_naturality {M N : T.Algebra} (f : M ⟶ N) :
    T.free.map f.f ≫ action N = action M ≫ f := by
  apply T.forget.map_injective
  exact f.h

@[ext]
structure NaturalSection (T : Monad C) where
  app (M : T.Algebra) : M ⟶ T.free.obj M.A
  natural {M N : T.Algebra} (f : M ⟶ N) : f ≫ app N = app M ≫ T.free.map f.f
  section_action (M : T.Algebra) : app M ≫ action M = 𝟙 M

def NaturalSection.separation (s : NaturalSection T) : MonadSeparation T where
  sectionMap :=
    { app := fun X => (s.app (T.free.obj X)).f
      naturality := fun _ _ f => congrArg T.forget.map (s.natural (T.free.map f)) }
  section_mul X := congrArg T.forget.map (s.section_action (T.free.obj X))
  left_linear X := (s.app (T.free.obj X)).h.symm
  right_linear X := congrArg T.forget.map (s.natural (action (T.free.obj X)))

def sections (s : MonadSeparation T) : NaturalSection T where
  app M := (s.freeRetract M).i
  natural f := by
    apply T.forget.map_injective
    exact s.liftMap_naturality _ f
  section_action M := (s.freeRetract M).retract

theorem separable_iff : Nonempty (NaturalSection T) ↔ Nonempty (MonadSeparation T) :=
  ⟨fun ⟨s⟩ => ⟨s.separation⟩,fun ⟨s⟩ => ⟨sections s⟩⟩

def Semisimple (T : Monad C) := ∀ M : T.Algebra, IsSplitEpi (action M)

theorem semisimple_iff_retract : Semisimple T ↔ ∀ M : T.Algebra, ∃ X : C,
    Nonempty (Retract M (T.free.obj X)) := by
  constructor
  · intro h M
    let _ := h M
    exact ⟨M.A,⟨⟨section_ (action M),action M,IsSplitEpi.id _⟩⟩⟩
  · intro h M
    obtain ⟨X,⟨r⟩⟩ := h M
    refine ⟨⟨r.i ≫ T.free.map (T.η.app X) ≫ T.free.map r.r.f,?_⟩⟩
    rw [Category.assoc,Category.assoc,action_naturality]
    have e : T.free.map (T.η.app X) ≫ action (T.free.obj X) = 𝟙 _ := by
      apply T.forget.map_injective
      exact T.right_unit X
    rw [← Category.assoc (T.free.map (T.η.app X)),e,Category.id_comp,r.retract]

theorem semisimple_iff_split : Semisimple T ↔ ∀ {M N : T.Algebra} (f : M ⟶ N),
    IsSplitEpi f ↔ IsSplitEpi f.f := by
  constructor
  · intro h M N f
    constructor
    · intro d
      exact ⟨⟨(section_ f).f,congrArg T.forget.map (IsSplitEpi.id f)⟩⟩
    · intro d
      let _ := h N
      refine ⟨⟨section_ (action N) ≫ T.free.map (section_ f.f) ≫ action M,?_⟩⟩
      rw [Category.assoc,Category.assoc,← action_naturality,← Functor.map_comp_assoc,
        IsSplitEpi.id,T.free.map_id,Category.id_comp,IsSplitEpi.id]
  · intro h M
    exact (h (action M)).mpr ⟨⟨T.η.app M.A,M.unit⟩⟩

/-- The alternative separability datum in Proposition 6.3(iii). -/
structure SeparabilityElement (T : Monad C) where
  γ : 𝟭 C ⟶ T.toFunctor ⋙ T.toFunctor
  normalized (X : C) : γ.app X ≫ T.μ.app X = T.η.app X
  central (X : C) : γ.app (T.obj X) ≫ T.map (T.μ.app X) = T.map (γ.app X) ≫ T.μ.app (T.obj X)

def element (s : MonadSeparation T) : SeparabilityElement T where
  γ := T.η ≫ s.sectionMap
  normalized X := by simp [s.section_mul]
  central X := by
    simp only [NatTrans.comp_app,Category.assoc,← s.right_linear,Functor.map_comp,
      ← s.left_linear,T.left_unit_assoc]
    exact (T.right_unit_assoc X _).symm

def SeparabilityElement.separation (e : SeparabilityElement T) : MonadSeparation T where
  sectionMap :=
    { app := fun X => T.map (e.γ.app X) ≫ T.μ.app (T.obj X)
      naturality := by
        intro X Y f
        simp only [Functor.comp_map,Category.assoc,← T.μ.naturality,← Functor.map_comp_assoc]
        exact congrArg (fun u => T.map u ≫ T.μ.app (T.obj Y)) (e.γ.naturality f) }
  section_mul X := by
    dsimp only
    rw [Category.assoc,← T.assoc,← Functor.map_comp_assoc,e.normalized,T.right_unit]
    rfl
  left_linear X := by
    dsimp only
    rw [Functor.map_comp,Category.assoc,T.assoc,← T.μ.naturality_assoc]
    rfl
  right_linear X := by
    dsimp only
    rw [← e.central,← e.central,Category.assoc,← Functor.map_comp,← T.assoc,
      Functor.map_comp]
    exact (e.γ.naturality_assoc (T.μ.app X) (T.map (T.μ.app X)))

theorem separable_iff_element : Nonempty (MonadSeparation T) ↔ Nonempty (SeparabilityElement T) :=
  ⟨fun ⟨s⟩ => ⟨element s⟩,fun ⟨e⟩ => ⟨e.separation⟩⟩

end CatLib.MonadAlgebras

namespace CatLib.MonadSeparation
open CategoryTheory
universe u v

section
variable {C : Type u} [Category.{v} C] {T : Monad C} (s : MonadSeparation T)

/-- The algebra maps `R ⟶ T.free.obj R.A` are natural in `R`. -/
def counitSection : 𝟭 T.Algebra ⟶ T.forget ⋙ T.free where
  app R := (s.freeRetract R).i
  naturality {R S} f := by
    apply Monad.Algebra.Hom.ext
    exact s.liftMap_naturality R f

/-- The free–forgetful counit has section `s.counitSection`, so that
`s.counitSection ≫ T.adj.counit = 𝟙 _`. -/
@[reassoc (attr := simp)]
theorem counitSection_counit : s.counitSection ≫ T.adj.counit = 𝟙 _ := by
  apply NatTrans.ext
  funext R
  have h : T.adj.counit.app R = (s.freeRetract R).r := by
    apply Monad.Algebra.Hom.ext
    change T.map (𝟙 R.A) ≫ R.a = R.a
    simp
  rw [NatTrans.comp_app, h]
  exact (s.freeRetract R).retract

end

end CatLib.MonadSeparation
