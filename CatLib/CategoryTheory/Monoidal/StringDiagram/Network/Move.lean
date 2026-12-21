/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:31:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Network.Ports

/-! # Rebracketing and incidence at boundary ports -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}
open Diagram Colors
variable {V W : Type}

namespace Ports

def Carries (V : Type) (i : (a.obj (palette I)).carrier ≃ (b.obj (palette I)).carrier) :=
  ∀ p : Ports V a, ∃ q : Ports V b, ∀ f, q.read f = i (p.read f)

theorem Carries.trans {i : (a.obj (palette I)).carrier ≃ (b.obj (palette I)).carrier}
    {j : (b.obj (palette I)).carrier ≃ (x.obj (palette I)).carrier}
    (h : Carries V i) (k : Carries V j) : Carries V (i.trans j) := by
  intro p
  obtain ⟨q,H⟩ := h p
  obtain ⟨r,K⟩ := k q
  exact ⟨r,fun f => by rw [K,H]; rfl⟩

theorem Carries.prod {i : (a.obj (palette I)).carrier ≃ (b.obj (palette I)).carrier}
    {j : (x.obj (palette I)).carrier ≃ (y.obj (palette I)).carrier}
    (h : Carries V i) (k : Carries V j) :
    Carries (a := a ⋆ᵇ x) (b := b ⋆ᵇ y) V (i.prodCongr j) := by
  intro t; cases t
  rename_i p q
  obtain ⟨r,H⟩ := h p
  obtain ⟨s,K⟩ := k q
  exact ⟨.pair r s,fun f => Prod.ext (H f) (K f)⟩

theorem move (V : Type) (e : Move I a b) :
    ∃ i : (a.obj (palette I)).carrier ≃ (b.obj (palette I)).carrier,
      (e.iso (palette I)).hom = perm i ∧ Carries V i ∧ Carries V i.symm := by
  induction e with
  | refl => exact ⟨Equiv.refl _,rfl,fun p => ⟨p,fun _ => rfl⟩,fun p => ⟨p,fun _ => rfl⟩⟩
  | assoc =>
    refine ⟨Equiv.prodAssoc _ _ _,rfl,?_,?_⟩
    · intro t; cases t; rename_i t r; cases t; rename_i p q
      exact ⟨.pair p (.pair q r),fun _ => rfl⟩
    · intro t; cases t; rename_i p t; cases t; rename_i q r
      exact ⟨.pair (.pair p q) r,fun _ => rfl⟩
  | left =>
    refine ⟨Equiv.punitProd _,rfl,?_,fun p => ⟨.pair .empty p,fun _ => rfl⟩⟩
    intro t; cases t; rename_i a p
    exact ⟨p,fun _ => rfl⟩
  | right =>
    refine ⟨Equiv.prodPUnit _,rfl,?_,fun p => ⟨.pair p .empty,fun _ => rfl⟩⟩
    intro t; cases t; rename_i p a
    exact ⟨p,fun _ => rfl⟩
  | symm e h =>
    obtain ⟨i,t,H,K⟩ := h
    refine ⟨i.symm,?_,K,H⟩
    change (e.iso (palette I)).inv = perm i.symm
    apply (cancel_epi (e.iso (palette I)).hom).mp
    rw [Iso.hom_inv_id,t,perm_trans]
    rw [Equiv.self_trans_symm]
    rfl
  | trans e f h k =>
    obtain ⟨i,t,H,K⟩ := h
    obtain ⟨j,u,L,M⟩ := k
    exact ⟨i.trans j,by rw [Move.iso,Iso.trans_hom,t,u,perm_trans],H.trans L,M.trans K⟩
  | pair e f h k =>
    obtain ⟨i,t,H,K⟩ := h
    obtain ⟨j,u,L,M⟩ := k
    exact ⟨i.prodCongr j,by rw [Move.iso,tensorIso_hom,t,u,tensor_perm],H.prod L,K.prod M⟩

end Ports
end CatLib.StringDiagram
