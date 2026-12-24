/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:12:22 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableMonad

/-! # Separable functors and counit splittings

Rafael's criterion for a right adjoint and the resulting bimodule
section of monad multiplication. See Chen, Lemmas 2.2 and 3.1.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

/-- A natural retraction of the action of a functor on Hom sets. -/
structure FunctorSeparation (G : D ⥤ C) where
  lift {X Y : D} : (G.obj X ⟶ G.obj Y) → (X ⟶ Y)
  retract {X Y : D} (f : X ⟶ Y) : lift (G.map f) = f
  pre {X Y Z : D} (f : X ⟶ Y) (g : G.obj Y ⟶ G.obj Z) :
    lift (G.map f ≫ g) = f ≫ lift g
  post {X Y Z : D} (f : G.obj X ⟶ G.obj Y) (g : Y ⟶ Z) :
    lift (f ≫ G.map g) = lift f ≫ g

namespace FunctorSeparation

variable (adj : F ⊣ G) (s : FunctorSeparation G)

include s in
theorem faithful : G.Faithful where
  map_injective {_ _} f g e := (s.retract f).symm.trans ((congrArg s.lift e).trans (s.retract g))

def sectionOfRight : 𝟭 D ⟶ G ⋙ F where
  app X := s.lift (adj.unit.app (G.obj X))
  naturality {X Y} f := by
    change f ≫ s.lift _ = s.lift _ ≫ F.map (G.map f)
    rw [← s.pre,← s.post]
    exact congrArg s.lift (adj.unit.naturality (G.map f))

theorem section_counit : s.sectionOfRight adj ≫ adj.counit = 𝟙 _ := by
  ext X
  change s.lift (adj.unit.app (G.obj X)) ≫ adj.counit.app X = 𝟙 X
  rw [← s.post,adj.right_triangle_components,← G.map_id,s.retract]

/-- An arbitrary natural retract of the adjunction composite suffices. -/
def ofRetract (i : 𝟭 D ⟶ G ⋙ F) (p : G ⋙ F ⟶ 𝟭 D) (e : i ≫ p = 𝟙 _) :
    FunctorSeparation G where
  lift {X Y} f := i.app X ≫ F.map f ≫ p.app Y
  retract {X Y} f := by
    have t : F.map (G.map f) ≫ p.app Y = p.app X ≫ f := p.naturality f
    rw [t,← Category.assoc]
    have v : i.app X ≫ p.app X = 𝟙 X := NatTrans.congr_app e X
    rw [v,Category.id_comp]
  pre {X Y Z} f g := by
    have t : f ≫ i.app Y = i.app X ≫ F.map (G.map f) := i.naturality f
    rw [F.map_comp,Category.assoc,← Category.assoc f,t,Category.assoc]
  post {X Y Z} f g := by
    have t : F.map (G.map g) ≫ p.app Z = p.app Y ≫ g := p.naturality g
    simp only [F.map_comp,Category.assoc,t]

include adj in
theorem iff_counit : Nonempty (FunctorSeparation G) ↔
    ∃ i : 𝟭 D ⟶ G ⋙ F, i ≫ adj.counit = 𝟙 _ :=
  ⟨fun ⟨u⟩ => ⟨u.sectionOfRight adj,u.section_counit adj⟩,
    fun ⟨i,e⟩ => ⟨ofRetract i _ e⟩⟩

include adj in
theorem iff_retract : Nonempty (FunctorSeparation G) ↔
    Nonempty (Retract (𝟭 D) (G ⋙ F)) :=
  ⟨fun ⟨u⟩ => ⟨⟨u.sectionOfRight adj,adj.counit,u.section_counit adj⟩⟩,
    fun ⟨p⟩ => ⟨ofRetract p.i p.r p.retract⟩⟩

def monadOfSection (i : 𝟭 D ⟶ G ⋙ F) (e : i ≫ adj.counit = 𝟙 _) :
    MonadSeparation adj.toMonad where
  sectionMap :=
    { app := fun X => G.map (i.app (F.obj X))
      naturality := fun X Y f => by
        simpa only [Functor.comp_obj,Functor.id_map,Functor.comp_map,G.map_comp] using!
          congrArg G.map (i.naturality (F.map f)) }
  section_mul X := by
    change G.map _ ≫ G.map (adj.counit.app (F.obj X)) = 𝟙 _
    rw [← G.map_comp,show i.app (F.obj X) ≫ adj.counit.app _ = 𝟙 _ from NatTrans.congr_app e _,G.map_id]
  left_linear X := by
    simpa only [Functor.comp_obj,Functor.comp_map,G.map_comp] using!
      congrArg G.map (adj.counit.naturality (i.app (F.obj X))).symm
  right_linear X := by
    simpa only [Functor.comp_obj,Functor.comp_map,Functor.id_map,G.map_comp] using!
      congrArg G.map (i.naturality (adj.counit.app (F.obj X)))

def monad (s : FunctorSeparation G) : MonadSeparation adj.toMonad :=
  monadOfSection adj (s.sectionOfRight adj) (s.section_counit adj)

end FunctorSeparation
end CatLib
