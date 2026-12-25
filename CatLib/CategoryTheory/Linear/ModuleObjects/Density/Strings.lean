/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:26:43 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Products
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Tuples
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Endomorphisms


/-! # Changing categories in a restriction theorem and cutting tensor diagrams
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
open CatLib.TensorNerve MonoidalCategory

theorem pre_square (R : A ⥤ B) (T : C ⥤ D) (e : A ≌ C) (i : B ≌ D)
    (comm : R ⋙ i.functor ≅ e.functor ⋙ T) (H G : B ⥤ E)
    (h : Function.Bijective (pre T (i.inverse ⋙ H) (i.inverse ⋙ G))) :
    Function.Bijective (pre R H G) := by
  have b := (pre_equivalence e.functor (T ⋙ i.inverse ⋙ H) (T ⋙ i.inverse ⋙ G)).comp
    (h.comp (pre_equivalence i.inverse H G))
  have w : (e.functor ⋙ T) ⋙ i.inverse ≅ R :=
    isoWhiskerRight comm.symm i.inverse ≪≫ isoWhiskerLeft R i.unitIso.symm
  exact pre_iso (F := H) (G := G) w b

variable [MonoidalCategory C] [MonoidalCategory D]

theorem empty_hom {X Y : Strings C 0} (f g : X ⟶ Y) : f = g := by
  apply Diagram.Hom.ext
  funext i j a
  obtain rfl : i = j := Fin.ext (by omega)
  apply (cancel_epi (X.unit i).hom).mp
  exact (f.unit i).trans (g.unit i).symm

/-- In arity zero every functor on the diagram categories is an equivalence. -/
def map_empty (R : Strings C 0 ⥤ Strings D 0) : Strings C 0 ≌ Strings D 0 :=
  CategoryTheory.Equivalence.mk R ((CategoryTheory.Functor.const _).obj (empty C))
    (NatIso.ofComponents (fun X => (emptyIso X).symm) (fun _ => empty_hom _ _))
    (NatIso.ofComponents (fun X => (emptyIso (R.obj (empty C))).symm ≪≫ emptyIso X)
      (fun _ => empty_hom _ _))

/-- Applying a monoidal functor on intervals commutes with the first cut. -/
def map_cut (R : C ⥤ D) [R.Monoidal] (n : ℕ) :
    Diagram.map R (Fin (n+2)) ⋙ cut D n ≅
    cut C n ⋙ R.prod (Diagram.map R (Fin (n+1))) := Iso.refl _

theorem pre_step (R : C ⥤ D) [R.Monoidal] (n : ℕ) (H G : Strings D (n+1) ⥤ E)
    (h : Function.Bijective (pre (R.prod (Diagram.map R (Fin (n+1))))
      (TensorNerve.join D n ⋙ H) (TensorNerve.join D n ⋙ G))) :
    Function.Bijective (pre (Diagram.map R (Fin (n+2))) H G) :=
  pre_square _ _ (step C n).symm (step D n).symm (map_cut R n) H G h

variable {n : ℕ}

/-- Fix the tail, leaving just the initial letter variable. -/
def fixTail (H : C ⥤ E) (X : Strings C n) :
    tensorRight (X.edge (bot_le : ⊥ ≤ ⊤)) ⋙ H ≅
      Prod.sectL C X ⋙ TensorNerve.join C n ⋙ total H (Fin (n+2)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V f
    change H.map (f ▷ X.edge (bot_le : ⊥ ≤ ⊤)) ≫ 𝟙 _ =
      𝟙 _ ≫ H.map (f ⊗ₘ 𝟙 (X.edge (bot_le : ⊥ ≤ ⊤)))
    rw [tensorHom_id, id_comp, comp_id])

/-- Fix the head and vary the remaining letters. -/
def fixHead (H : C ⥤ E) (X : C) :
    total (tensorLeft X ⋙ H) (Fin (n+1)) ≅
      Prod.sectR X (Strings C n) ⋙ TensorNerve.join C n ⋙ total H (Fin (n+2)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V f
    change H.map (X ◁ f.app (bot_le : ⊥ ≤ ⊤)) ≫ 𝟙 _ =
      𝟙 _ ≫ H.map (𝟙 X ⊗ₘ f.app (bot_le : ⊥ ≤ ⊤))
    rw [id_tensorHom, id_comp, comp_id])

end CatLib.ModuleObjects.Density
