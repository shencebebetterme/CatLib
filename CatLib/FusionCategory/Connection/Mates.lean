/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:51:44 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Root

/-! # Lifting maps of odd translations by adjunction

When the elementary horizontal arrow `F` has a right adjoint `B`, maps
between the odd translations `X ⋙ F` and `Y ⋙ F` can be lifted by first
lifting maps between `X` and `Y ⋙ F ⋙ B`. The counit commuting with the
vertical crossing is the only compatibility condition on the adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {C : Type*} [Category* C] {G X Y Z F B : C ⥤ C}
    {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G} {ζ : G ⋙ Z ≅ Z ⋙ G}
    {φ : G ⋙ F ≅ F ⋙ G} {β : G ⋙ B ≅ B ⋙ G} {R : C}

namespace Factors.Compatible

theorem right {u : X ⟶ Y} (a : Factors.Compatible u χ ψ) (φ : G ⋙ F ≅ F ⋙ G) :
    Factors.Compatible (Functor.whiskerRight u F) (joinIso χ φ) (joinIso ψ φ) := by
  intro M
  rw [joinIso_hom,joinIso_hom,Functor.whiskerRight_app,Functor.whiskerRight_app,
    ← Category.assoc,← F.map_comp,a,F.map_comp,Category.assoc,Category.assoc]
  exact congrArg (F.map (χ.hom.app M) ≫ ·) (φ.hom.naturality (u.app M))

theorem left {u : X ⟶ Y} (a : Factors.Compatible u χ ψ) (φ : G ⋙ F ≅ F ⋙ G) :
    Factors.Compatible (Functor.whiskerLeft F u) (joinIso φ χ) (joinIso φ ψ) := by
  intro M
  rw [joinIso_hom,joinIso_hom,Functor.whiskerLeft_app,Functor.whiskerLeft_app,
    ← Category.assoc,← u.naturality,Category.assoc,Category.assoc]
  exact congrArg (X.map (φ.hom.app M) ≫ ·) (a (F.obj M))

theorem associate (χ : G ⋙ X ≅ X ⋙ G) (φ : G ⋙ F ≅ F ⋙ G) (β : G ⋙ B ≅ B ⋙ G) :
    Factors.Compatible (Functor.associator X F B).hom (joinIso (joinIso χ φ) β)
      (joinIso χ (joinIso φ β)) := by
  intro M
  simp only [Functor.associator_hom_app,joinIso_hom,Category.id_comp,G.map_id,
    Functor.comp_obj,Category.comp_id,Functor.comp_map,B.map_comp,Category.assoc]

end Factors.Compatible

namespace FullAt

theorem of_evaluation {K : Type*} [Category* K] (H : K ⥤ C ⥤ C)
    (k : ∀ t, G ⋙ H.obj t ≅ H.obj t ⋙ G)
    (maps : ∀ {a b : K} (f : a ⟶ b), Factors.Compatible (H.map f) (k a) (k b))
    (ff : (H ⋙ (evaluation C C).obj R).FullyFaithful)
    (a b : K) : FullAt R (k a) (k b) := by
  intro u
  let v := ff.preimage (X := a) (Y := b) u
  exact ⟨H.map v,maps v,ff.map_preimage u⟩

theorem target_iso (f : FullAt R χ ζ) {j : Y ≅ Z} (h : Factors.Compatible j.hom ψ ζ) :
    FullAt R χ ψ := by
  intro u
  obtain ⟨v,hv,ev⟩ := f (u ≫ j.hom.app R)
  exact ⟨v ≫ j.inv,hv.comp h.inverse,by
    rw [NatTrans.comp_app,ev,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]⟩

theorem source_iso (f : FullAt R ζ χ) {j : Y ≅ Z} (h : Factors.Compatible j.hom ψ ζ) :
    FullAt R ψ χ := by
  intro u
  obtain ⟨v,hv,ev⟩ := f (j.inv.app R ≫ u)
  exact ⟨j.hom ≫ v,h.comp hv,by rw [NatTrans.comp_app,ev,Iso.hom_inv_id_app_assoc]⟩

/-- Lift the right mate in the even translation spaces, then compose
its horizontal extension with the counit. -/
theorem odd (adj : F ⊣ B)
    (cap : ∀ M, adj.counit.app (G.obj M) =
      (joinIso β φ).hom.app M ≫ G.map (adj.counit.app M))
    (f : FullAt R χ (joinIso ψ β)) : FullAt R (joinIso χ φ) ψ := by
  intro u
  obtain ⟨v,hv,ev⟩ := f (adj.homEquiv (X.obj R) (Y.obj R) u)
  let w : X ⋙ F ⟶ Y := {
    app M := (adj.homEquiv (X.obj M) (Y.obj M)).symm (v.app M)
    naturality := by
      intro M N p
      change F.map (X.map p) ≫ F.map (v.app N) ≫ adj.counit.app (Y.obj N) =
        (F.map (v.app M) ≫ adj.counit.app (Y.obj M)) ≫ Y.map p
      rw [← Category.assoc,← F.map_comp,v.naturality,F.map_comp,Category.assoc,
        Category.assoc]
      exact congrArg (F.map (v.app M) ≫ ·) (adj.counit.naturality (Y.map p)) }
  refine ⟨w,?_,?_⟩
  · intro M
    change (F.map (v.app (G.obj M)) ≫ adj.counit.app (Y.obj (G.obj M))) ≫ ψ.hom.app M =
      (joinIso χ φ).hom.app M ≫ G.map (F.map (v.app M) ≫ adj.counit.app (Y.obj M))
    have e : adj.counit.app (Y.obj (G.obj M)) ≫ ψ.hom.app M =
        F.map (B.map (ψ.hom.app M)) ≫ adj.counit.app (G.obj (Y.obj M)) :=
      (adj.counit.naturality (ψ.hom.app M)).symm
    have q := hv M
    rw [joinIso_hom,← Category.assoc] at q
    have n : F.map (G.map (v.app M)) ≫ φ.hom.app (B.obj (Y.obj M)) =
        φ.hom.app (X.obj M) ≫ G.map (F.map (v.app M)) := φ.hom.naturality _
    rw [Category.assoc,e,cap,joinIso_hom,joinIso_hom,G.map_comp]
    simp only [← Category.assoc,← F.map_comp]
    rw [q]
    simp only [F.map_comp,Category.assoc]
    rw [← Category.assoc (F.map (G.map _)),n,Category.assoc]
  change (adj.homEquiv _ _).symm (v.app R) = u
  rw [ev,Equiv.symm_apply_apply]

end FullAt

end CatLib.Connection
