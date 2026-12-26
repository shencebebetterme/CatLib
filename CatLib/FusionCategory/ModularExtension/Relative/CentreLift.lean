/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.CentralizerForget
public import CatLib.FusionCategory.ModularExtension.Relative.MonoidalIso

@[expose] public section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CatLib.FusionCenter.centerRigid
/-!
# Functors to the Drinfeld centre with isomorphic underlying functors

Let `G` and `G'` be braided functors from `P` to the Drinfeld centre of `F`, such that every object
of `F` is a retract of the underlying object of some `G' X`. The half-braidings of the values of `G`
and `G'` are determined by the underlying monoidal functors, so a monoidal isomorphism between these
is an isomorphism in the centre: `CatLib.TensorCategory.Center.monoidallyIso_of_forget`.
-/

universe v v₁ u u₁

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {F : Type u} [Category.{v} F] [MonoidalCategory F]

/-- A morphism that commutes with the half-braidings at an object commutes with them at every
retract. -/
theorem whiskerRight_comp_halfBraiding_of_retract {Y Y' : Center F}
    (g : Y.1 ⟶ Y'.1) {U V : F} (r : Retract U V)
    (h : g ▷ V ≫ (Y'.2.β V).hom = (Y.2.β V).hom ≫ V ◁ g) :
    g ▷ U ≫ (Y'.2.β U).hom = (Y.2.β U).hom ≫ U ◁ g := by
  calc g ▷ U ≫ (Y'.2.β U).hom
      = g ▷ U ≫ Y'.1 ◁ r.i ≫ Y'.1 ◁ r.r ≫ (Y'.2.β U).hom := by
        rw [← whiskerLeft_comp_assoc, r.retract, whiskerLeft_id, Category.id_comp]
    _ = Y.1 ◁ r.i ≫ (g ▷ V ≫ (Y'.2.β V).hom) ≫
          r.r ▷ Y'.1 := by
        rw [Y'.2.naturality r.r, ← whisker_exchange_assoc, Category.assoc]
    _ = Y.1 ◁ r.i ≫ (Y.2.β V).hom ≫ r.r ▷ Y.1 ≫ U ◁ g := by
        rw [h, Category.assoc, whisker_exchange]
    _ = (Y.2.β U).hom ≫ U ◁ g := by
        rw [← Y.2.naturality_assoc r.r, ← whiskerLeft_comp_assoc, r.retract,
          whiskerLeft_id, Category.id_comp]

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [BraidedCategory P]

/-- The half-braiding of a value of a braided functor at the underlying object of another value. -/
theorem halfBraiding_obj_obj (G : P ⥤ Center F) [G.Braided] (X Y : P) :
    ((G.obj X).2.β ((G ⋙ Center.forget F).obj Y)).hom =
      μ (G ⋙ Center.forget F) X Y ≫ (G ⋙ Center.forget F).map (β_ X Y).hom ≫ δ (G ⋙ Center.forget F) Y X := by
  have h : (β_ (G.obj X) (G.obj Y)).hom = μ G X Y ≫ G.map (β_ X Y).hom ≫ δ G Y X := by
    rw [Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have h1 := congrArg (Center.forget F).map h
  rw [forget_map_braiding_hom, Functor.map_comp, Functor.map_comp] at h1
  exact h1.trans (congrArg₂ (fun a b => a ≫ (Center.forget F).map (G.map (β_ X Y).hom) ≫ b)
    (Category.id_comp _).symm (Category.comp_id _).symm)

/-- A monoidal isomorphism between the underlying functors of two braided functors to the centre
commutes with the half-braidings. -/
theorem whiskerRight_comp_halfBraiding_of_isMonoidal (G G' : P ⥤ Center F) [G.Braided]
    [G'.Braided] (hdom : ∀ U : F, ∃ X : P, Nonempty (Retract U ((G'.obj X).1)))
    (θ : G ⋙ Center.forget F ≅ G' ⋙ Center.forget F) [NatTrans.IsMonoidal θ.hom] (X : P) (U : F) :
    θ.hom.app X ▷ U ≫ ((G'.obj X).2.β U).hom =
      ((G.obj X).2.β U).hom ≫ U ◁ θ.hom.app X := by
  obtain ⟨Y, ⟨r⟩⟩ := hdom U
  refine whiskerRight_comp_halfBraiding_of_retract (Y := G.obj X) (Y' := G'.obj X)
    (θ.hom.app X) r ?_
  let H := G ⋙ Center.forget F
  let H' := G' ⋙ Center.forget F
  have hθ (A B : P) : μ H A B ≫ θ.hom.app (A ⊗ B) = (θ.hom.app A ⊗ₘ θ.hom.app B) ≫ μ H' A B :=
    NatTrans.IsMonoidal.tensor A B
  have hδ (A B : P) : θ.hom.app (A ⊗ B) ≫ δ H' A B = δ H A B ≫ (θ.hom.app A ⊗ₘ θ.hom.app B) := by
    rw [← cancel_epi (μ H A B), reassoc_of% hθ, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc]
    exact Category.comp_id _
  have h1 : (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ μ H' X Y ≫ H'.map (β_ X Y).hom ≫ δ H' Y X =
      (μ H X Y ≫ H.map (β_ X Y).hom ≫ δ H Y X) ≫ (θ.hom.app Y ⊗ₘ θ.hom.app X) := by
    rw [← reassoc_of% hθ, ← θ.hom.naturality_assoc, hδ, Category.assoc, Category.assoc]
  rw [← cancel_epi ((G.obj X).1 ◁ θ.hom.app Y)]
  refine (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·)
    (MonoidalCategory.tensorHom_def' (θ.hom.app X) (θ.hom.app Y)).symm
      (halfBraiding_obj_obj G' X Y)).trans (h1.trans ?_))
  rw [MonoidalCategory.tensorHom_def]
  refine (congrArg (· ≫ _) (halfBraiding_obj_obj G X Y).symm).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((G.obj X).2.naturality (θ.hom.app Y)).symm)).trans (Category.assoc _ _ _)

/-- **Braided functors to the centre with isomorphic underlying functors.**  Let every object of `F`
be a retract of the underlying object of some `G' X`. Two braided functors `G` and `G'` to the
Drinfeld centre of `F` are monoidally isomorphic when the underlying functors are. -/
theorem monoidallyIso_of_forget {G G' : P ⥤ Center F} [G.Braided] [G'.Braided]
    (hdom : ∀ U : F, ∃ X : P, Nonempty (Retract U ((G'.obj X).1)))
    (h : Functor.MonoidallyIso (G ⋙ Center.forget F) (G' ⋙ Center.forget F)) : Functor.MonoidallyIso G G' := by
  obtain ⟨θ, hθ⟩ := h
  let t (X : P) : G.obj X ⟶ G'.obj X :=
    Center.Hom.mk (θ.hom.app X) (whiskerRight_comp_halfBraiding_of_isMonoidal G G' hdom θ X)
  have (X : P) : IsIso (t X) :=
    have : IsIso ((Center.forget F).map (t X)) := inferInstanceAs (IsIso (θ.hom.app X))
    isIso_of_reflects_iso (t X) (Center.forget F)
  refine ⟨NatIso.ofComponents (fun X => asIso (t X)) fun f => (Center.forget _).map_injective (θ.hom.naturality f), ?_⟩
  constructor
  · exact (Center.forget _).map_injective ((congrArg (· ≫ _) (Category.id_comp _).symm).trans
      (hθ.unit.trans (Category.id_comp _)))
  · intro X Y
    exact (Center.forget _).map_injective ((congrArg (· ≫ _) (Category.id_comp _).symm).trans
      ((hθ.tensor X Y).trans (congrArg (_ ≫ ·) (Category.id_comp _))))

end Center

end CatLib.TensorCategory
