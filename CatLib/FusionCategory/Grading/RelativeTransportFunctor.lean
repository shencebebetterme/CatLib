/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected proofs adapted for CatLib from quantum-topology cc485809,
GCentre/Crossing.
-/
module

public import CatLib.FusionCategory.Grading.RelativeTransport

/-!
# Functoriality of transport through a homogeneous component

The transported arrow is uniquely characterized by its value against
the chosen test. Thus all choices are canonically isomorphic.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory Anchor
attribute [local instance] neutralMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {k : Type*} [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] {γ : SemisimpleGrading k C G}
local notation "ss" => SemisimpleMultitensorCategory.semisimple (k := k) (C := C)
local notation "R" => RelativeCenter (ObjectProperty.ι (component k γ 1))

/-- A crossing of degree `g` of an object `A` of the `G`-centre. -/
structure Crossing (γ : SemisimpleGrading k C G) (g : G) (A : (RelativeCenter (component k γ 1).ι)) where
  /-- The crossed object. -/
  pt : (RelativeCenter (component k γ 1).ι)
  /-- The isomorphisms `W ⊗ A ≅ B ⊗ W` for `W` of degree `g`. -/
  e (W : C) (hW : component k γ g W) : W ⊗ A.1 ≅ pt.1 ⊗ W
  /-- The isomorphisms are natural. -/
  natural {W W' : C} (hW : component k γ g W) (hW' : component k γ g W') (f : W ⟶ W') :
    f ▷ A.1 ≫ (e W' hW').hom = (e W hW).hom ≫ pt.1 ◁ f
  /-- The isomorphism at `W ⊗ Y`, for `Y` of degree `1`. -/
  tensor_right (W Y : C) (hW : component k γ g W) (hY : component k γ 1 Y)
    (h : component k γ g (W ⊗ Y)) :
    (e (W ⊗ Y) h).hom = (α_ W Y A.1).hom ≫ W ◁ (swap A Y hY).inv ≫ (α_ W A.1 Y).inv ≫
      (e W hW).hom ▷ Y ≫ (α_ pt.1 W Y).hom
  /-- The isomorphism at `X ⊗ W`, for `X` of degree `1`. -/
  tensor_left (X W : C) (hX : component k γ 1 X) (hW : component k γ g W)
    (h : component k γ g (X ⊗ W)) :
    (e (X ⊗ W) h).hom = (α_ X W A.1).hom ≫ X ◁ (e W hW).hom ≫ (α_ X pt.1 W).inv ≫
      (pt.2.β ⟨X,hX⟩).inv ▷ W ≫ (α_ pt.1 X W).hom

namespace Crossing

variable {A B E : (RelativeCenter (component k γ 1).ι)}

@[simp] theorem comp_f (f : A ⟶ B) (g : B ⟶ E) : (f ≫ g).f = f.f ≫ g.f := rfl
@[simp] theorem id_f (X : (RelativeCenter (component k γ 1).ι)) : (𝟙 X : X ⟶ X).f = 𝟙 X.1 := rfl
@[simp] theorem add_f (f g : A ⟶ B) : (f + g).f = f.f + g.f := rfl
@[simp] theorem smul_f (r : k) (f : A ⟶ B) : (r • f).f = r • f.f := rfl


variable {g : G}

/-- The inverse isomorphisms are natural. -/
@[reassoc]
theorem inv_natural (c : Crossing γ g A) {W W' : C} (hW : component k γ g W)
    (hW' : component k γ g W') (f : W ⟶ W') :
    c.pt.1 ◁ f ≫ (c.e W' hW').inv = (c.e W hW).inv ≫ f ▷ A.1 := by
  rw [Iso.comp_inv_eq, Category.assoc, c.natural hW hW' f, Iso.inv_hom_id_assoc]

/-- A morphism `h` of the crossings lies over `f` when it carries the isomorphisms of the one
to those of the other. -/
def IsOver (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) (h : c.pt ⟶ c'.pt) : Prop :=
  ∀ W (hW : component k γ g W), (c.e W hW).hom ≫ h.f ▷ W = W ◁ f.f ≫ (c'.e W hW).hom

/-- The identity lies over the identity. -/
theorem isOver_id (c : Crossing γ g A) : c.IsOver c (𝟙 A) (𝟙 c.pt) := fun W hW => by simp

/-- A composite lies over the composite. -/
theorem IsOver.comp {c : Crossing γ g A} {c' : Crossing γ g B} {c'' : Crossing γ g E}
    {f : A ⟶ B} {f' : B ⟶ E} {h : c.pt ⟶ c'.pt} {h' : c'.pt ⟶ c''.pt} (H : c.IsOver c' f h)
    (H' : c'.IsOver c'' f' h') : c.IsOver c'' (f ≫ f') (h ≫ h') := fun W hW => by
  rw [comp_f, comp_whiskerRight, reassoc_of% H W hW, H' W hW, comp_f,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A sum lies over the sum. -/
theorem IsOver.add {c : Crossing γ g A} {c' : Crossing γ g B} {f f' : A ⟶ B}
    {h h' : c.pt ⟶ c'.pt} (H : c.IsOver c' f h) (H' : c.IsOver c' f' h') :
    c.IsOver c' (f + f') (h + h') := fun W hW => by
  simp [H W hW, H' W hW]

/-- A scalar multiple lies over the scalar multiple. -/
theorem IsOver.smul {c : Crossing γ g A} {c' : Crossing γ g B} {f : A ⟶ B}
    {h : c.pt ⟶ c'.pt} (r : k) (H : c.IsOver c' f h) : c.IsOver c' (r • f) (r • h) :=
  fun W hW => by simp [H W hW]

variable (a : Anchor k γ g)

include a in
/-- A morphism out of a crossed object is determined by its composite with the isomorphism at
the anchor. -/
theorem hom_ext (c : Crossing γ g A) {Q : C} {h h' : c.pt.1 ⟶ Q}
    (H : (c.e a.V a.mem).hom ≫ h ▷ a.V = (c.e a.V a.mem).hom ≫ h' ▷ a.V) : h = h' :=
  a.eq_of_whiskerRight ((cancel_epi _).1 H)

include a in
/-- At most one morphism lies over a morphism. -/
theorem IsOver.unique {c : Crossing γ g A} {c' : Crossing γ g B} {f : A ⟶ B}
    {h h' : c.pt ⟶ c'.pt} (H : c.IsOver c' f h) (H' : c.IsOver c' f h') : h = h' :=
  RelativeCenter.Hom.ext (hom_ext a c ((H _ _).trans (H' _ _).symm))

/-- The underlying morphism of `lift`. -/
def liftHom (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) : c.pt.1 ⟶ c'.pt.1 :=
  a.restrict fun W hW => (c.e W hW).inv ≫ W ◁ f.f ≫ (c'.e W hW).hom

/-- The underlying morphism of `lift` carries the isomorphisms of the one crossing to those of
the other. -/
theorem e_liftHom (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) (W : C)
    (hW : component k γ g W) :
    (c.e W hW).hom ≫ liftHom a c c' f ▷ W = W ◁ f.f ≫ (c'.e W hW).hom := by
  rw [liftHom, ← a.eq_whiskerRight _ ?_ ?_ W hW]
  · simp
  · intro W W' hW hW' m
    rw [c.inv_natural_assoc hW hW' m, ← whisker_exchange_assoc, c'.natural hW hW' m]
    simp
  · intro W Y hW hY h
    have hf : Y ◁ f.f ≫ (swap B Y hY).inv = (swap A Y hY).inv ≫ f.f ▷ Y :=
      by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (f.comm ⟨Y,hY⟩).symm
    rw [Iso.inv_comp_eq, c.tensor_right W Y hW hY h, c'.tensor_right W Y hW hY h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, hom_inv_whiskerRight_assoc]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hf,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]

/-- The morphism of crossings that lies over a morphism. -/
def lift (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) : c.pt ⟶ c'.pt :=
  ⟨liftHom a c c' f, fun U => by
    obtain ⟨X,hX⟩ := U
    change _ ▷ X ≫ (swap c'.pt X hX).hom = (swap c.pt X hX).hom ≫ X ◁ _
    rw [← cancel_epi (swap c.pt X hX).inv, Iso.inv_hom_id_assoc]
    refine a.eq_of_whiskerRight ?_
    have hXW : component k γ g (X ⊗ a.V) := by simpa using component_tensor k ss γ hX a.mem
    have h1 := e_liftHom a c c' f (X ⊗ a.V) hXW
    have h2 := e_liftHom a c c' f a.V a.mem
    rw [c.tensor_left X a.V hX a.mem hXW, c'.tensor_left X a.V hX a.mem hXW] at h1
    simp only [Category.assoc] at h1
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h2,
      MonoidalCategory.whiskerLeft_comp_assoc, cancel_epi, cancel_epi] at h1
    rw [associator_inv_naturality_middle_assoc, cancel_epi,
      ← associator_naturality_left, ← cancel_mono (α_ c'.pt.1 X a.V).inv] at h1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
    simp only [comp_whiskerRight]
    erw [reassoc_of% h1, inv_hom_whiskerRight, Category.comp_id]⟩

/-- The morphism `lift` lies over its morphism. -/
theorem isOver_lift (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) :
    c.IsOver c' f (lift a c c' f) :=
  e_liftHom a c c' f

/-- A morphism over `f` is `lift f`. -/
theorem IsOver.eq_lift {c : Crossing γ g A} {c' : Crossing γ g B} {f : A ⟶ B}
    {h : c.pt ⟶ c'.pt} (H : c.IsOver c' f h) : h = lift a c c' f :=
  H.unique a (isOver_lift a c c' f)

/-- Crossings of isomorphic objects are isomorphic. -/
@[simps]
def liftIso (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ≅ B) : c.pt ≅ c'.pt where
  hom := lift a c c' f.hom
  inv := lift a c' c f.inv
  hom_inv_id := ((isOver_lift a c c' f.hom).comp (isOver_lift a c' c f.inv)).unique a
    (by rw [f.hom_inv_id]; exact isOver_id c)
  inv_hom_id := ((isOver_lift a c' c f.inv).comp (isOver_lift a c c' f.hom)).unique a
    (by rw [f.inv_hom_id]; exact isOver_id c')

/-- The crossing obtained by splitting the component projector. -/
def ofAnchor (A : R) : Crossing γ g A where
  pt := a.translate A
  e := a.objE A
  natural := a.objE_natural A
  tensor_right := a.objE_tensor_right A
  tensor_left := a.objE_tensor_left A

/-- Transport an object and its relative central arrows past one degree. -/
def functor : R ⥤ R where
  obj A := (ofAnchor a A).pt
  map f := lift a (ofAnchor a _) (ofAnchor a _) f
  map_id _ := (isOver_lift a _ _ _).unique a (isOver_id _)
  map_comp f g := (isOver_lift a _ _ _).unique a
    ((isOver_lift a _ _ f).comp (isOver_lift a _ _ g))

instance : (functor a).Additive where
  map_add := by
    intro A B f g
    let X := ofAnchor a A
    let Y := ofAnchor a B
    exact (isOver_lift a X Y (f + g)).unique a
      ((isOver_lift a X Y f).add (isOver_lift a X Y g))

instance : (functor a).Linear k where
  map_smul := by
    intro A B f r
    let X := ofAnchor a A
    let Y := ofAnchor a B
    exact (isOver_lift a X Y (r • f)).unique a ((isOver_lift a X Y f).smul r)

/-- Translation by one degree acts by conjugation on the grading. -/
theorem degree {h : G} {A : R} (hA : component k γ h A.1) :
    component k γ (g * h * g⁻¹) ((functor a).obj A).1 := by
  let r : Retract (a.obj A) ((a.V ⊗ A.1) ⊗ a.V') :=
    ⟨a.objIn A,a.objOut A,a.objIn_objOut A⟩
  let : Mono r.i := ⟨fun {Z} f h e => by
    simpa only [Category.assoc, Retract.retract, Category.comp_id] using e =≫ r.r⟩
  change component k γ _ (a.obj A)
  apply (simpleSupport _).prop_of_mono r.i
  exact component_tensor k ss γ (component_tensor k ss γ a.mem hA) a.mem'

end Crossing
end CatLib.SemisimpleGrading
