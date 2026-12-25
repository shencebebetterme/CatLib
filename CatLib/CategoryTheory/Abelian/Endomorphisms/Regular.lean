/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:09:23 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.Evaluation
public import CatLib.CategoryTheory.Abelian.ModuleEilenbergWatts

/-! # Extension from the regular module

Use the balanced universal property of the Eilenberg–Watts presentation.
Only the first functor has to preserve colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable {R : Type u} [Ring R] {D : Type*} [Category.{u} D] [Abelian D]
  {F G : ModuleCat.{u} R ⥤ D}
local notation "M" => ModuleCat.of R R

variable [F.Additive] [PreservesColimitsOfSize.{u,u} F]

theorem regular_ext {X : ModuleCat.{u} R} {Y : D} {f g : F.obj X ⟶ Y}
    (h : ∀ x : (M) ⟶ X, F.map x ≫ f = F.map x ≫ g) : f = g :=
  (ModuleEilenbergWatts.presentation F).hom_ext h

theorem regular_natTrans_ext {s t : F ⟶ G} (h : s.app (M) = t.app (M)) : s = t := by
  refine NatTrans.ext (funext fun X => regular_ext fun x => ?_)
  rw [s.naturality, h, t.naturality]

/-- The additive form accommodates noncommutative ground rings. -/
theorem extends_regular [G.Additive] : Extends (M) F G := by
  intro a ha
  have descend (X : ModuleCat.{u} R) : ∃ t : F.obj X ⟶ G.obj X,
      ∀ x : (M) ⟶ X, F.map x ≫ t = a ≫ G.map x := by
    let b := (Preadditive.leftComp (G.obj X) a).comp (G.mapAddHom (X := M) (Y := X))
    apply ExistsUnique.exists
    apply (ModuleEilenbergWatts.presentation F).universal b
    intro r x
    change a ≫ G.map (r ≫ x) = F.map r ≫ a ≫ G.map x
    rw [G.map_comp, ← assoc, ← ha, assoc]
  choose t ht using descend
  have nat {X Y} (f : X ⟶ Y) : F.map f ≫ t Y = t X ≫ G.map f := by
    apply regular_ext
    intro x
    rw [← F.map_comp_assoc, ht, G.map_comp, ← assoc (F.map x), ht, assoc]
  have e : t (M) = a := by simpa using ht (M) (𝟙 _)
  exact ⟨⟨t, @nat⟩, e, fun s hs => regular_natTrans_ext (hs.trans e.symm)⟩

variable [G.Additive] [PreservesColimitsOfSize.{u,u} G]

/-- A comparison of cocontinuous additive functors is an isomorphism
as soon as its component at the regular module is. -/
theorem isIso_of_regular (t : F ⟶ G) [IsIso (t.app (M))] : IsIso t := by
  have h (x : (M) ⟶ (M)) :
      G.map x ≫ inv (t.app (M)) = inv (t.app (M)) ≫ F.map x := by
    apply (cancel_epi (t.app (M))).mp
    rw [← t.naturality_assoc, IsIso.hom_inv_id, comp_id, IsIso.hom_inv_id_assoc]
  obtain ⟨s, hs, _⟩ := extends_regular (F := G) (G := F) _ h
  refine ⟨s, regular_natTrans_ext ?_, regular_natTrans_ext ?_⟩ <;>
    simp [hs]

end CatLib.Endomorphisms
