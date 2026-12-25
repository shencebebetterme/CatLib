/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:21:25 +08:00
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.HomCongr


/-! # Transport of restriction bijections under isomorphisms and equivalences
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E]

/-- Restriction on natural transformations. -/
abbrev pre (R : A ⥤ B) (F G : B ⥤ C) : (F ⟶ G) → (R ⋙ F ⟶ R ⋙ G) :=
  whiskerLeft R

theorem pre_equivalence (R : A ⥤ B) [R.IsEquivalence] (F G : B ⥤ C) :
    Function.Bijective (pre R F G) :=
  (FullyFaithful.ofFullyFaithful ((whiskeringLeft A B C).obj R)).map_bijective F G

theorem pre_iso {R S : A ⥤ B} (e : R ≅ S) {F G : B ⥤ C}
    (h : Function.Bijective (pre R F G)) : Function.Bijective (pre S F G) := by
  have eq : pre S F G = (isoWhiskerRight e F).homCongr (isoWhiskerRight e G) ∘ pre R F G := by
    funext f
    apply NatTrans.ext
    funext X
    change f.app (S.obj X) =
      F.map (e.inv.app X) ≫ f.app (R.obj X) ≫ G.map (e.hom.app X)
    rw [← f.naturality, ← F.map_comp_assoc, e.inv_hom_id_app, F.map_id, id_comp]
  rw [eq]
  exact (Equiv.bijective _).comp h

theorem pre_iso_target {R : A ⥤ B} {F G F' G' : B ⥤ C} (e : F ≅ F') (i : G ≅ G')
    (h : Function.Bijective (pre R F G)) : Function.Bijective (pre R F' G') := by
  have eq : pre R F' G' ∘ e.homCongr i = (isoWhiskerLeft R e).homCongr
      (isoWhiskerLeft R i) ∘ pre R F G := by
    funext f
    exact NatTrans.ext (funext fun _ => rfl)
  exact ((e.homCongr i).bijective.of_comp_iff _).mp (eq.symm ▸ (Equiv.bijective _).comp h)

theorem post_bijective (R : B ⥤ C) (F G : A ⥤ B)
    (h : ∀ a b, Function.Bijective (R.map : (F.obj a ⟶ G.obj b) → _)) :
    Function.Bijective (fun t : F ⟶ G => whiskerRight t R) := by
  constructor
  · intro f g e
    exact NatTrans.ext (funext fun a => (h a a).1 (NatTrans.congr_app e a))
  · intro t
    choose f hf using fun a => (h a a).2 (t.app a)
    refine ⟨{ app := f, naturality := ?_ }, NatTrans.ext (funext hf)⟩
    intro a b u
    apply (h a b).1
    rw [R.map_comp, R.map_comp, hf, hf]
    exact t.naturality u

end CatLib.ModuleObjects.Density
