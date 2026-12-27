/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:45:22 +08:00
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.End

/-! # Transport of a cowedge along a morphism of bifunctors -/

@[expose] public section
namespace CategoryTheory.Limits.Cowedge
open Category Opposite
set_option backward.isDefEq.respectTransparency false

variable {D C : Type*} [Category* D] [Category* C] {F G : Dᵒᵖ ⥤ D ⥤ C}

/-- Precompose the universal family on the diagonal. -/
def precomp (f : F ⟶ G) (c : Cowedge G) : Cowedge F :=
  Cowedge.mk c.pt (fun i => (f.app (op i)).app i ≫ c.π i) fun i j g => by
    have h : (F.map g.op).app i ≫ (f.app (op i)).app i =
        (f.app (op j)).app i ≫ (G.map g.op).app i := congr_app (f.naturality g.op) i
    rw [← assoc, h, assoc, Cowedge.condition c g, ← assoc, ← assoc,
      (f.app (op j)).naturality]

/-- Rebracketing a coend does not require choosing a new colimit object. -/
def isColimitPrecomp (e : F ≅ G) (c : Cowedge G) (t : IsColimit c) :
    IsColimit (precomp e.hom c) := by
  have fac (d : Cowedge F) (i : D) :
      c.π i ≫ t.desc (precomp e.inv d) = (e.inv.app (op i)).app i ≫ d.π i :=
    t.fac (precomp e.inv d) (.right i)
  refine Multicofork.IsColimit.mk _ (fun d => t.desc (precomp e.inv d)) ?_ ?_
  · intro d i
    change ((e.hom.app (op i)).app i ≫ c.π i) ≫ _ = d.π i
    rw [assoc, fac, ← assoc]
    exact (congrArg (fun f => f ≫ d.π i) (congr_app (e.hom_inv_id_app (op i)) i)).trans
      (id_comp _)
  · intro d f hf
    apply Cowedge.IsColimit.hom_ext t
    intro i
    rw [fac, ← hf i]
    change c.π i ≫ f = (e.inv.app (op i)).app i ≫ ((e.hom.app (op i)).app i ≫ c.π i) ≫ f
    rw [assoc, ← assoc]
    exact ((congrArg (fun g => g ≫ c.π i ≫ f)
      (congr_app (e.inv_hom_id_app (op i)) i)).trans (id_comp _)).symm

/-- Existence and uniqueness in terms of the diagonal legs. -/
theorem existsUnique_desc {c : Cowedge F} (t : IsColimit c) (d : Cowedge F) :
    ∃! h : c.pt ⟶ d.pt, ∀ i, c.π i ≫ h = d.π i :=
  ⟨t.desc d, fun i => t.fac d (.right i), fun _ h =>
    Cowedge.IsColimit.hom_ext t fun i => (h i).trans (t.fac d (.right i)).symm⟩

end CategoryTheory.Limits.Cowedge
