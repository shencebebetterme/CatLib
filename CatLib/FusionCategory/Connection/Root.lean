/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:38:50 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Restriction
public import CatLib.FusionCategory.Connection.Composition

/-! # Lifting a horizontal summand from the root

A category of horizontal translations acts by endofunctors. Every map
in that category commutes with vertical translation. Full faithfulness
of evaluation at a vertex then suffices to lift split pairs there.
Only one of the horizontal objects needs a comparison isomorphism,
to identify the composite translation with its tag.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {C D : Type*} [Category* C] [Category* D]
  {X Y Z G : C ⥤ C} {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G}
  {ζ : G ⋙ Z ≅ Z ⋙ G} {A : C}

/-- Split pairs at a single vertex lift to split pairs commuting with
the vertical edge. -/
def SplitsAt (A : C) (χ : G ⋙ X ≅ X ⋙ G) (ψ : G ⋙ Y ≅ Y ⋙ G) : Prop :=
  ∀ (i : Y.obj A ⟶ X.obj A) (p : X.obj A ⟶ Y.obj A), i ≫ p = 𝟙 _ →
    ∃ (u : Y ⟶ X) (v : X ⟶ Y), Factors.Compatible u ψ χ ∧ Factors.Compatible v χ ψ ∧
      u.app A = i ∧ v.app A = p ∧ u ≫ v = 𝟙 _

theorem Factors.Compatible.inverse {j : X ≅ Z} (h : Factors.Compatible j.hom χ ζ) :
    Factors.Compatible j.inv ζ χ := by
  intro M
  apply (cancel_epi (j.hom.app (G.obj M))).mp
  rw [Iso.hom_inv_id_app_assoc,← Category.assoc,h,Category.assoc,← G.map_comp,
    Iso.hom_inv_id_app,G.map_id]
  exact (Category.comp_id _).symm

theorem SplitsAt.of_full (inc : FullAt A ψ χ) (proj : FullAt A χ ψ)
    (faith : FaithfulAt A ψ) : SplitsAt A χ ψ := by
  intro i p ip
  obtain ⟨u,hu,eu⟩ := inc i
  obtain ⟨v,hv,ev⟩ := proj p
  refine ⟨u,v,hu,hv,eu,ev,faith _ (hu.comp hv) ?_⟩
  rw [NatTrans.comp_app,eu,ev,ip]

/-- An isomorphism of the ambient translation transports the lifting property. -/
theorem SplitsAt.of_iso (j : X ≅ Z) (h : Factors.Compatible j.hom χ ζ)
    (lift : SplitsAt A ζ ψ) : SplitsAt A χ ψ := by
  intro i p ip
  obtain ⟨u,v,hu,hv,eu,ev,uv⟩ := lift (i ≫ j.hom.app A) (j.inv.app A ≫ p)
    (by rw [Category.assoc,Iso.hom_inv_id_app_assoc,ip])
  refine ⟨u ≫ j.inv,j.hom ≫ v,hu.comp h.inverse,h.comp hv,?_,?_,?_⟩
  · rw [NatTrans.comp_app,eu,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  · rw [NatTrans.comp_app,ev,Iso.hom_inv_id_app_assoc]
  rw [Category.assoc,Iso.inv_hom_id_assoc,uv]

/-- The root evaluation is fully faithful on the category of tags.
Compatibility is required on every map, including those that split a
reducible horizontal composite. -/
theorem SplitsAt.of_evaluation (H : D ⥤ C ⥤ C)
    (k : ∀ t, G ⋙ H.obj t ≅ H.obj t ⋙ G)
    (maps : ∀ {a b : D} (f : a ⟶ b), Factors.Compatible (H.map f) (k a) (k b))
    (ff : (H ⋙ (evaluation C C).obj A).FullyFaithful)
    (a b : D) : SplitsAt A (k a) (k b) := by
  intro i p ip
  let u := ff.preimage (X := b) (Y := a) i
  let v := ff.preimage (X := a) (Y := b) p
  have eu : (H.map u).app A = i := ff.map_preimage i
  have ev : (H.map v).app A = p := ff.map_preimage p
  refine ⟨H.map u,H.map v,maps u,maps v,eu,ev,?_⟩
  have e : u ≫ v = 𝟙 b := by
    apply ff.map_injective
    rw [Functor.map_comp,CategoryTheory.Functor.map_id]
    exact (congrArg₂ (· ≫ ·) eu ev).trans ip
  rw [← H.map_comp,e,H.map_id]

variable {𝕜 L : Type*} [Field 𝕜] [Fintype L] [DecidableEq L] [Preadditive C]
    [Linear 𝕜 C] {V : L → C} {d m : L → L → ℕ} {R : L → L → Prop}
    {h : Horizontal V X d} {g : Vertical V G R} [X.Additive] [G.Additive] [G.Linear 𝕜]

theorem Factors.cut_of_lift (f : Factors 𝕜 d m) (s : Basis 𝕜 V) (c : Crossing 𝕜 h g χ)
    {r w : L} (paths : f.Reaches c r) (single : ∀ y, m r y = if y = w then 1 else 0)
    (iso : Y.obj (V r) ≅ V w) (lift : SplitsAt (V r) χ ψ) :
    Nonempty (Cut f h χ ψ) := by
  let a : Fin (m r w) := ⟨0,by simp [single]⟩
  obtain ⟨u,v,hu,hv,eu,ev,uv⟩ := lift (iso.hom ≫ f.into h r w a)
    (f.out h r w a ≫ iso.inv) (by
      rw [Category.assoc,← Category.assoc (f.into _ _ _ _),Factors.dual,ite_eq_left rfl,
        Category.id_comp,Iso.hom_inv_id])
  have base : (v ≫ u).app (V r) = f.projector h r := by
    rw [NatTrans.comp_app,eu,ev,Category.assoc,Iso.inv_hom_id_assoc,
      f.projector_root h single a]
  exact ⟨u,v,uv,hu,f.identify s c _ (hv.comp hu) paths base⟩

end CatLib.Connection
