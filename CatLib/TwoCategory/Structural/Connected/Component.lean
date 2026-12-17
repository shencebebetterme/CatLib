/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:13:40 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Local
public import CatLib.TwoCategory.TwoVect.Module.Induced
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-! # The full bicategory of 2-condensates of an object

A 2-condensation `G ⇄ X` means a retract `𝟙 X ◁ (g ≫ f)` in
the hom category. For simple `G` the simple condensates are precisely
the simple objects linked to `G`. A family of such condensations
extends to any direct sum of their targets, keeping the same source.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] {G : B}

/-- The full object subbicategory cut out by a 2-condensation from `G`.
The condensation is a property of the object, so choices do not enter
its morphisms. -/
@[ext] structure Component (G : B) where
  obj : B
  condenses : Nonempty (Condensation G obj)

namespace Component

/-- The original object is its own condensate. -/
def base (G : B) : Component G :=
  ⟨G, ⟨Condensation.ofEquivalence (Bicategory.Equivalence.id G)⟩⟩

instance : Bicategory.{w,v} (Component G) := inducedBicategory obj

/-- Inclusion preserves all hom categories on the nose. -/
def inclusion (G : B) : StrictPseudofunctor (Component G) B := inducedProjection obj

instance [Bicategory.Strict B] : Bicategory.Strict (Component G) where
  id_comp {X Y} := Strict.id_comp (a := X.obj) (b := Y.obj)
  comp_id {X Y} := Strict.comp_id (a := X.obj) (b := Y.obj)
  assoc {W X Y Z} := Strict.assoc (a := W.obj) (b := X.obj) (c := Y.obj) (d := Z.obj)
  leftUnitor_eqToIso {X Y} := Strict.leftUnitor_eqToIso (a := X.obj) (b := Y.obj)
  rightUnitor_eqToIso {X Y} := Strict.rightUnitor_eqToIso (a := X.obj) (b := Y.obj)
  associator_eqToIso {W X Y Z} := Strict.associator_eqToIso
    (a := W.obj) (b := X.obj) (c := Y.obj) (d := Z.obj)

/-- The two legs of an adjoint equivalence between component objects
already lie in the component. -/
def liftEquivalence {X Y : Component G} (e : Bicategory.Equivalence X.obj Y.obj) :
    Bicategory.Equivalence X Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := e.hom) (g := e.inv) e.unit e.counit

/-- A component object is functorially closed under a further condensation
in the sense that `G ⇄ X ⇄ Y` exhibits `Y` in this component. -/
def target (X : Component G) {Y : B} (d : Condensation X.obj Y) : Component G :=
  ⟨Y, ⟨X.condenses.some.comp d⟩⟩

instance [HasAdjoints B] : HasAdjoints (Component G) where
  isLeftAdjoint {X Y} f := by
    let p : X.obj ⟶ Y.obj := f
    let := HasAdjoints.isLeftAdjoint p
    let q := Bicategory.rightAdjoint p
    let a := Bicategory.Adjunction.ofIsLeftAdjoint p
    exact Bicategory.IsLeftAdjoint.mk (B := Component G) (f := f) (g := q)
      ⟨a.unit, a.counit, a.left_triangle, a.right_triangle⟩
  isRightAdjoint {X Y} f := by
    let p : X.obj ⟶ Y.obj := f
    let := HasAdjoints.isRightAdjoint p
    let q := Bicategory.leftAdjoint p
    let a := Bicategory.Adjunction.ofIsRightAdjoint p
    exact Bicategory.IsRightAdjoint.mk (B := Component G) (g := f) (f := q)
      ⟨a.unit, a.counit, a.left_triangle, a.right_triangle⟩

/-- A splitting in the ambient category automatically stays inside
the component. This includes nonunital condensation monads. -/
theorem complete (h : IsCondensationComplete B) : IsCondensationComplete (Component G) := by
  intro X e m
  let n : CondensationMonad (X := X.obj) e :=
    ⟨m.mul, m.comul, m.assoc, m.left_linear, m.right_linear, m.special⟩
  obtain ⟨s⟩ := h n
  exact ⟨⟨X.target s.condensation, ⟨s.condensation.f, s.condensation.g, s.condensation.retraction⟩,
    s.iso, s.mul, s.comul⟩⟩

/-- A sum in the ambient bicategory represents the same families of
arrows when restricted to the component. -/
def liftSum {ι : Type*} {D : ι → Component G} {P : Component G}
    (q : DirectSum (fun i => (D i).obj) P.obj) : DirectSum D P where
  π := q.π
  ι₀ := q.ι₀
  universal X := q.universal X.obj
  couniversal X := q.couniversal X.obj
  diagonal := q.diagonal
  offDiagonal := q.offDiagonal

/-- Taking a direct sum of targets preserves generation by a *single*
condensation. On the diagonal, the two legs recover the retracts of
the individual identities. Off-diagonal entries are zero. -/
def sumCondensation {ι : Type*} (D : ι → Component G) {P : B}
    (q : DirectSum (fun i => (D i).obj) P) : Condensation G P := by
  let c (i : ι) := (D i).condenses.some
  let f := q.toProductCone.lift (fun i => (c i).f)
  let g := q.toCoproductCocone.desc (fun i => (c i).g)
  refine ⟨f, g, q.identityRetract _ fun i => (c i).retraction.trans (Retract.ofIso ?_)⟩
  exact (((α_ (q.ι₀ i) g f).symm ▷ᵢ q.π i) ≪≫ α_ _ _ _ ≪≫
    ((q.toCoproductCocone.ιDesc (fun j => (c j).g) i) ▷ᵢ _) ≪≫
    (_ ◁ᵢ q.toProductCone.liftπ (fun j => (c j).f) i)).symm

theorem sums (h : HasFiniteSums B) : HasFiniteSums (Component G) := by
  intro n D
  obtain ⟨P, ⟨q⟩⟩ := h n (fun i => (D i).obj)
  exact ⟨⟨P, ⟨sumCondensation D q⟩⟩, ⟨liftSum q⟩⟩

variable [∀ X Y : B, Abelian (X ⟶ Y)]

instance (X Y : Component G) : Abelian (X ⟶ Y) := inferInstanceAs (Abelian (X.obj ⟶ Y.obj))

variable {k : Type t} [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

instance (X Y : Component G) : Linear k (X ⟶ Y) := inferInstanceAs (Linear k (X.obj ⟶ Y.obj))

instance [LocallyFiniteSemisimple k B] : LocallyFiniteSemisimple k (Component G) where
  finite X Y := LocallyFiniteSemisimple.finite (k := k) X.obj Y.obj
  semisimple {X Y} f := LocallyFiniteSemisimple.semisimple (k := k) (X := X.obj) (Y := Y.obj) f
  whiskerLeft_add {X Y Z} := LocallyAdditive.whiskerLeft_add (X := X.obj) (Y := Y.obj) (Z := Z.obj)
  add_whiskerRight {X Y Z} := LocallyAdditive.add_whiskerRight (X := X.obj) (Y := Y.obj) (Z := Z.obj)
  whiskerLeft_smul {X Y Z} := LocallyLinear.whiskerLeft_smul (k := k)
    (X := X.obj) (Y := Y.obj) (Z := Z.obj)
  smul_whiskerRight {X Y Z} := LocallyLinear.smul_whiskerRight (k := k)
    (X := X.obj) (Y := Y.obj) (Z := Z.obj)

end Component
end CatLib.TwoCategory
