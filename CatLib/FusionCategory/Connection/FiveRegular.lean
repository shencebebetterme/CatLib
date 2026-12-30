/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:54:05 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Pentavalent
public import CatLib.FusionCategory.Connection.Mates
public import CatLib.FusionCategory.Connection.RightAction

/-! # Flat pentavalent tensors on a regular component -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category Functor.LaxMonoidal
attribute [local instance] endofunctorMonoidalCategory

/-- Change a root object without changing any crossing. -/
theorem FullAt.root_iso {C : Type*} [Category* C] {X Y G : C ⥤ C}
    {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G} {A B : C}
    (h : FullAt A χ ψ) (e : B ≅ A) : FullAt B χ ψ := by
  intro u
  obtain ⟨p,t,v⟩ := h (X.map e.inv ≫ u ≫ Y.map e.hom)
  refine ⟨p,t,?_⟩
  apply (cancel_mono (Y.map e.hom)).mp
  rw [← p.naturality e.hom,v,← X.map_comp_assoc,e.hom_inv_id,X.map_id,id_comp]

namespace RightAction
variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A]
    [Preadditive A] [Preadditive C] {k : Type*} [Field k] [Linear k A] [Linear k C]
    {L : A ⥤ C ⥤ C} [L.LaxMonoidal] {G : C ⥤ C} {R : C}
    (a : RightAction k L G R)

/-- The successive horizontal translations are isomorphic, compatibly
with the vertical action, to one translation. -/
private def Represents {X : C ⥤ C} (φ : G ⋙ X ≅ X ⋙ G) : Prop :=
  ∃ (U : A) (e : X ≅ L.obj U), Factors.Compatible e.hom φ (a.χ U)

private theorem prepend (U : A) {X : C ⥤ C} {φ : G ⋙ X ≅ X ⋙ G}
    (h : a.Represents φ) : a.Represents (joinIso (a.χ U) φ) := by
  obtain ⟨Y,e,g⟩ := h
  let := a.invertible
  exact ⟨U ⊗ Y,Functor.isoWhiskerLeft (L.obj U) e ≪≫ asIso (μ L U Y),
    (g.left (a.χ U)).comp (a.binary U Y)⟩

theorem full_five (U : A) :
    FullAt R (slideFive (a.χ U)) (Y := 𝟭 C) (Iso.refl G) := by
  have t : a.Represents (a.χ U) := by
    refine ⟨U,Iso.refl _,fun Z => ?_⟩
    simp
  obtain ⟨V,e,w⟩ := a.prepend U (a.prepend U (a.prepend U (a.prepend U t)))
  have v := (FullAt.of_evaluation L a.χ a.maps a.ff V (𝟙_ A)).source_iso w
  intro f
  obtain ⟨p,hp,ep⟩ := v (f ≫ (ε L).app R)
  refine ⟨p ≫ a.drop,?_,?_⟩
  · have d : Factors.Compatible a.drop (a.χ (𝟙_ A)) (Iso.refl G) := by
      intro Z
      exact (comp_id (a.drop.app (G.obj Z))).trans (a.unary Z)
    exact hp.comp d
  · let := a.unit
    rw [NatTrans.comp_app,ep,assoc]
    have g : (ε L).app R ≫ a.drop.app R = 𝟙 _ := by
      apply (cancel_mono ((ε L).app R)).mp
      rw [assoc,← NatTrans.comp_app,a.retract]
      simp
    rw [g]
    exact comp_id f

end RightAction

variable {k I : Type*} [Field k] [Fintype I] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {V : I → C} {X G : C ⥤ C} {R S : I → I → Prop}
    (b : Basis k V) (h : Vertical V X R) (g : Vertical V G S)

variable [X.Additive] [X.Linear k] [G.Additive] [G.Linear k] (χ : G ⋙ X ≅ X ⋙ G)

theorem exists_pentavalent [DecidableEq I] (x i j l r : I)
    (a : R x i) (d : R i j) (e : R j l) (f : R l r) (t : R r x)
    (full : FullAt (V x) (slideFive χ) (Y := 𝟭 C) (Iso.refl G)) :
    ∃ P : I → I → I → I → I → k, P x i j l r = 1 ∧
      ∀ y v i j l r w, S y v → S y w → moveFive (cell b h g χ) P y v i j l r w =
        if v = w then P v i j l r else 0 := by
  let c : (five X).obj (V x) ⟶ V x :=
    (X ⋙ X ⋙ X ⋙ X).map (h.out x i) ≫ (X ⋙ X ⋙ X).map (h.out i j) ≫
    (X ⋙ X).map (h.out j l) ≫ X.map (h.out l r) ≫ h.out r x
  obtain ⟨p,hp,ep⟩ := full c
  have flat (Z : C) : p.app (G.obj Z) = (slideFive χ).hom.app Z ≫ G.map (p.app Z) := by
    exact (comp_id (p.app (G.obj Z))).symm.trans (hp Z)
  refine ⟨pentavalent b h p,?_,transport_five b h g χ p flat⟩
  rw [pentavalent,ep]
  apply (b.scale x).injective
  rw [LinearEquiv.apply_symm_apply,b.scale_apply,one_smul]
  simp only [readFive,c,Functor.comp_map,← Functor.map_comp_assoc,h.dual x i a,h.dual i j d,
    h.dual j l e,h.dual l r f,h.dual r x t,X.map_id,id_comp]


end CatLib.Connection
