/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:00:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
public import Canon.CategoryTheory.Monad.CentralHopfMonad.Centralizer

/-! # The central coend in either bracketing

For the identity functor CatLib takes the coend of Xᘁ ⊗ (V ⊗ X).
The centralizer in R637–638 uses (Xᘁ ⊗ V) ⊗ X. Change the legs
along the associator, keeping the same object and universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory Limits Opposite MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false

section Reindex
variable {D C : Type*} [Category* D] [Category* C] {F G : Dᵒᵖ ⥤ D ⥤ C}

/-- Precompose the universal family on the diagonal. -/
def preCowedge (f : F ⟶ G) (c : Cowedge G) : Cowedge F :=
  Cowedge.mk c.pt (fun i => (f.app (op i)).app i ≫ c.π i) fun i j g => by
    have h : (F.map g.op).app i ≫ (f.app (op i)).app i =
        (f.app (op j)).app i ≫ (G.map g.op).app i := congr_app (f.naturality g.op) i
    rw [← assoc, h, assoc, Cowedge.condition c g, ← assoc, ← assoc,
      (f.app (op j)).naturality]

/-- Rebracketing a coend does not require choosing a new colimit object. -/
def preCowedgeIsColimit (e : F ≅ G) (c : Cowedge G) (t : IsColimit c) :
    IsColimit (preCowedge e.hom c) := by
  have fac (d : Cowedge F) (i : D) :
      c.π i ≫ t.desc (preCowedge e.inv d) = (e.inv.app (op i)).app i ≫ d.π i :=
    t.fac (preCowedge e.inv d) (.right i)
  refine Multicofork.IsColimit.mk _ (fun d => t.desc (preCowedge e.inv d)) ?_ ?_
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

end Reindex

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

def conjugationIso (V : C) :
    conjBifunctor V ≅ integrand (tensorLeft V) (𝟭 C) :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => α_ (X.unop)ᘁ V Y)
    (fun g => associator_naturality_right _ _ g))
    fun f => NatTrans.ext (funext fun Y => associator_naturality_left (rightAdjointMate f.unop) V Y)

/-- Move from a universal natural family for the identity to the central coend. -/
def asCentralCoend (Q : Centralizer (𝟭 C)) : CategoryTheory.Centralizer C where
  cowedge V := preCowedge (conjugationIso V).hom (Q V).cowedge
  isColimit V := preCowedgeIsColimit (conjugationIso V) _ (Q V).isColimit

@[simp] theorem asCentralCoend_ι (Q : Centralizer (𝟭 C)) (V X : C) :
    (asCentralCoend Q).ι V X = (α_ Xᘁ V X).hom ≫ (Q V).part.coeff X := rfl

/-- The inverse construction returns CatLib's universal family. -/
def ofCentralCoend (Z : CategoryTheory.Centralizer C) : Centralizer (𝟭 C) :=
  fun V => universalOfColimit (preCowedge (conjugationIso V).inv (Z.cowedge V))
    (preCowedgeIsColimit (conjugationIso V).symm _ (Z.isColimit V))

@[simp] theorem ofCentralCoend_coeff (Z : CategoryTheory.Centralizer C) (V X : C) :
    (ofCentralCoend Z V).part.coeff X = (α_ Xᘁ V X).inv ≫ Z.ι V X :=
  (tensorLeftHomEquiv (V ⊗ X) X Xᘁ _).symm_apply_apply _

theorem centralizer_iff :
    Nonempty (Centralizer (𝟭 C)) ↔ Nonempty (CategoryTheory.Centralizer C) :=
  ⟨Nonempty.map asCentralCoend, Nonempty.map ofCentralCoend⟩

end CatLib.HopfDouble
