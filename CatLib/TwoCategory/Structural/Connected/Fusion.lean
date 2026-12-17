/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:20:58 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Dual
public import CatLib.TwoCategory.Structural.Connected.Finite

/-! # The unit component is a connected fusion 2-category

The full Gray monoid of condensates of the tensor unit is connected
and fusion. No assumption on connectedness of the ambient fusion
2-category enters. This establishes the component assertion in
Décoppet, *Drinfeld Centers and Morita Equivalence Classes of Fusion
2-Categories*, Example 1.2.3 (https://arxiv.org/abs/2211.04917).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B]

namespace Component
variable {G : B} {X Y Z : Component G}

/-- View a 1-cell of the component as an ambient 1-cell. -/
abbrev underlying (f : X ⟶ Y) : X.obj ⟶ Y.obj := f

theorem underlying_eqToHom (e : X = Y) :
    underlying (eqToHom e) = eqToHom (congrArg obj e) := by
  subst Y
  rfl

theorem underlying_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    underlying (f ≫ g) = underlying f ≫ underlying g := rfl

end Component

namespace Gray
namespace MonoidStructure
open Component
variable [Strict B] {G : MonoidStructure B}
local notation "C" => Component G.unit
local notation "U" => G.unitComponent
variable {X Y : Component G.unit}

/-- Both cusp isomorphisms of an ambient dual pair between component
objects lift along the inclusion. -/
def liftDualPair (p : G.DualPair X.obj Y.obj) : (U).DualPair X Y where
  ev := p.ev
  coev := p.coev
  zigIso := by
    let z := (U).zig (X := X) (Y := Y) p.ev p.coev
    have h : Component.underlying z = G.zig (X := X.obj) (Y := Y.obj) p.ev p.coev := by
      simp only [z,zig,underlying_comp,underlying_eqToHom]
      rfl
    exact eqToIso h ≪≫ p.zigIso
  zagIso := by
    let z := (U).zag (X := X) (Y := Y) p.ev p.coev
    have h : Component.underlying z = G.zag (X := X.obj) (Y := Y.obj) p.ev p.coev := by
      simp only [z,zag,underlying_comp,underlying_eqToHom]
      rfl
    exact p.zagIso ≪≫ eqToIso h.symm

/-- Rigidity restricts to the unit component. -/
theorem HasDuals.component (h : G.HasDuals) : (U).HasDuals where
  right X := by
    obtain ⟨Y,⟨d⟩⟩ := h.right X.obj
    let Z : C := ⟨Y, d.right_condenses X.condenses.some⟩
    exact ⟨Z, ⟨liftDualPair (G := G) (X := X) (Y := Z) d⟩⟩
  left Y := by
    obtain ⟨X,⟨d⟩⟩ := h.left Y.obj
    let Z : C := ⟨X, d.left_condenses Y.condenses.some⟩
    exact ⟨Z, ⟨liftDualPair (G := G) (X := Z) (Y := Y) d⟩⟩

end MonoidStructure

variable [Strict B] {G : MonoidStructure B} {k : Type*} [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- The unit component of a multifusion 2-category is multifusion. -/
theorem IsMultifusion.unitComponent (h : IsMultifusion k G) :
    IsMultifusion k G.unitComponent := by
  let := h.finite
  exact ⟨inferInstance, G.componentLinear h.linear, h.rigid.component⟩

/-- The unit component of a fusion 2-category is fusion. -/
theorem IsFusion.unitComponent (h : IsFusion k G) : IsFusion k G.unitComponent :=
  ⟨h.toIsMultifusion.unitComponent, h.simple⟩

/-- Any two simple objects in the unit component are linked. -/
theorem IsFusion.connected_unitComponent (h : IsFusion k G) :
    Connected (Component G.unit) := by
  let := h.finite
  let := h.simple
  exact Component.connected k G.unit

end Gray
end CatLib.TwoCategory
