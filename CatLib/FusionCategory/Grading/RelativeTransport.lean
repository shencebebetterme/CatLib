/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected proofs adapted for CatLib from quantum-topology cc485809,
GCentre/Crossing and GCentre/CrossingExists.
-/
module

public import CatLib.FusionCategory.Grading.RelativeAnchor

/-!
# Crossing a nonempty component in arbitrary rank

We commute a relative central object past every test of a fixed degree.
The split unit in the chosen homogeneous test replaces normalization by
the dimension. The resulting coefficient idempotent splits in the ambient
category, and its image acquires a relative half-braiding by contraction.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory TensorContraction
open CategoryTheory.Idempotents
open scoped Classical
attribute [local instance] neutralMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {k : Type*} [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] {γ : SemisimpleGrading k C G}
local notation "ss" => SemisimpleMultitensorCategory.semisimple (k := k) (C := C)
local notation "P" => component k γ 1
local notation "R" => RelativeCenter (ObjectProperty.ι (component k γ 1))

namespace Anchor
variable {g : G} (a : Anchor k γ g) (A : RelativeCenter (component k γ 1).ι)

def swap (W : C) (hw : P W) : A.1 ⊗ W ≅ W ⊗ A.1 := A.2.β ⟨W,hw⟩

theorem swap_natural {X Y : C} (hx : P X) (hy : P Y) (f : X ⟶ Y) :
    A.1 ◁ f ≫ (swap A Y hy).hom = (swap A X hx).hom ≫ f ▷ A.1 :=
  A.2.naturality ((P).homMk (X := ⟨X,hx⟩) (Y := ⟨Y,hy⟩) f)

theorem swap_inv_natural {X Y : C} (hx : P X) (hy : P Y) (f : X ⟶ Y) :
    f ▷ A.1 ≫ (swap A Y hy).inv = (swap A X hx).inv ≫ A.1 ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, swap_natural A hx hy, Iso.inv_hom_id_assoc]

theorem swap_tensor (X Y : C) (hx : P X) (hy : P Y) (h : P (X ⊗ Y)) :
    (swap A (X ⊗ Y) h).hom = (α_ A.1 X Y).inv ≫ (swap A X hx).hom ▷ Y ≫
      (α_ X A.1 Y).hom ≫ X ◁ (swap A Y hy).hom ≫ (α_ X Y A.1).inv :=
  RelativeCenter.inclusion_hexagon A ⟨X,hx⟩ ⟨Y,hy⟩

theorem swap_inv_tensor (X Y : C) (hx : P X) (hy : P Y) (h : P (X ⊗ Y)) :
    (swap A (X ⊗ Y) h).inv = (α_ X Y A.1).hom ≫ X ◁ (swap A Y hy).inv ≫
      (α_ X A.1 Y).inv ≫ (swap A X hx).inv ▷ Y ≫ (α_ A.1 X Y).hom := by
  apply Iso.inv_ext
  rw [swap_tensor A X Y hx hy h]
  simp

/-- The morphism `W ⊗ A ⟶ ((V ⊗ A) ⊗ V') ⊗ W` of which the crossing is cut out. -/
def cutIn (W : C) (hW : component k γ g W) : W ⊗ A.1 ⟶ ((a.V ⊗ A.1) ⊗ a.V') ⊗ W :=
  (expand a.r W).i ▷ A.1 ≫ (α_ a.V (a.V' ⊗ W) A.1).hom ≫
    a.V ◁ (swap A (a.V' ⊗ W) (a.retract_mem hW)).inv ≫ (α_ a.V A.1 (a.V' ⊗ W)).inv ≫
      (α_ (a.V ⊗ A.1) a.V' W).inv

/-- The morphism `((V ⊗ A) ⊗ V') ⊗ W ⟶ W ⊗ A` of which the crossing is cut out. -/
def cutOut (W : C) (hW : component k γ g W) : ((a.V ⊗ A.1) ⊗ a.V') ⊗ W ⟶ W ⊗ A.1 :=
  (α_ (a.V ⊗ A.1) a.V' W).hom ≫ (α_ a.V A.1 (a.V' ⊗ W)).hom ≫
    a.V ◁ (swap A (a.V' ⊗ W) (a.retract_mem hW)).hom ≫ (α_ a.V (a.V' ⊗ W) A.1).inv ≫
      (expand a.r W).r ▷ A.1

/-- The two morphisms compose to the loop. -/
@[reassoc]
theorem cutIn_cutOut (W : C) (hW : component k γ g W) :
    cutIn a A W hW ≫ cutOut a A W hW = 𝟙 (W ⊗ A.1) := by
  simp only [cutIn, cutOut, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Retract.retract]
  simp

/-- `cutIn` is natural. -/
theorem cutIn_natural {W W' : C} (hW : component k γ g W) (hW' : component k γ g W') (f : W ⟶ W') :
    f ▷ A.1 ≫ cutIn a A W' hW' = cutIn a A W hW ≫ ((a.V ⊗ A.1) ⊗ a.V') ◁ f := by
  have h := swap_inv_natural A (a.retract_mem hW) (a.retract_mem hW')
    (a.V' ◁ f)
  simp only [cutIn, Category.assoc]
  rw [← comp_whiskerRight_assoc, a.incl_naturality, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc]
  monoidal

/-- `cutOut` is natural. -/
theorem cutOut_natural {W W' : C} (hW : component k γ g W) (hW' : component k γ g W') (f : W ⟶ W') :
    ((a.V ⊗ A.1) ⊗ a.V') ◁ f ≫ cutOut a A W' hW' = cutOut a A W hW ≫ f ▷ A.1 := by
  have h := swap_natural A (a.retract_mem hW) (a.retract_mem hW') (a.V' ◁ f)
  simp only [cutOut, Category.assoc]
  rw [associator_naturality_right_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, a.proj_naturality,
    comp_whiskerRight]

/-- `cutIn` at `W ⊗ Y`, for `Y` of degree `1`. -/
theorem cutIn_tensor (W Y : C) (hW : component k γ g W) (hY : component k γ 1 Y)
    (hWY : component k γ g (W ⊗ Y)) :
    cutIn a A (W ⊗ Y) hWY = (α_ W Y A.1).hom ≫ W ◁ (swap A Y hY).inv ≫ (α_ W A.1 Y).inv ≫
      cutIn a A W hW ▷ Y ≫ (α_ ((a.V ⊗ A.1) ⊗ a.V') W Y).hom := by
  have hU := a.retract_mem hW
  have hUY : component k γ 1 ((a.V' ⊗ W) ⊗ Y) := (component k γ 1).prop_tensor hU hY
  have n := swap_inv_natural A hUY (a.retract_mem hWY) (α_ a.V' W Y).hom
  rw [swap_inv_tensor A _ Y hU hY hUY] at n
  simp only [cutIn, a.incl_tensor, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc a.V, n]
  calc
    _ = 𝟙 _ ⊗≫ ((expand a.r W).i ▷ (Y ⊗ A.1) ≫ (a.V ⊗ (a.V' ⊗ W)) ◁ (swap A Y hY).inv) ⊗≫
        a.V ◁ (swap A (a.V' ⊗ W) hU).inv ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- `cutOut` at `W ⊗ Y`, for `Y` of degree `1`. -/
theorem cutOut_tensor (W Y : C) (hW : component k γ g W) (hY : component k γ 1 Y)
    (hWY : component k γ g (W ⊗ Y)) :
    cutOut a A (W ⊗ Y) hWY = (α_ ((a.V ⊗ A.1) ⊗ a.V') W Y).inv ≫ cutOut a A W hW ▷ Y ≫
      (α_ W A.1 Y).hom ≫ W ◁ (swap A Y hY).hom ≫ (α_ W Y A.1).inv := by
  have hU := a.retract_mem hW
  have hUY : component k γ 1 ((a.V' ⊗ W) ⊗ Y) := (component k γ 1).prop_tensor hU hY
  have n := swap_natural A (a.retract_mem hWY) hUY (α_ a.V' W Y).inv
  rw [swap_tensor A _ Y hU hY hUY] at n
  simp only [cutOut, a.proj_tensor, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc a.V, ← n]
  calc
    _ = 𝟙 _ ⊗≫ a.V ◁ (swap A (a.V' ⊗ W) hU).hom ▷ Y ⊗≫
        ((a.V ⊗ (a.V' ⊗ W)) ◁ (swap A Y hY).hom ≫ (expand a.r W).r ▷ (Y ⊗ A.1)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The idempotent that the composites `cutOut ≫ cutIn` whisker. -/
def cutMap : (a.V ⊗ A.1) ⊗ a.V' ⟶ (a.V ⊗ A.1) ⊗ a.V' :=
  a.restrict fun W hW => cutOut a A W hW ≫ cutIn a A W hW

/-- `cutMap` whiskers to the composites `cutOut ≫ cutIn`. -/
theorem cutMap_whiskerRight (W : C) (hW : component k γ g W) :
    cutMap a A ▷ W = cutOut a A W hW ≫ cutIn a A W hW := by
  refine (a.eq_whiskerRight (fun W hW => cutOut a A W hW ≫ cutIn a A W hW) ?_ ?_ W hW).symm
  · intro W W' hW hW' f
    rw [reassoc_of% cutOut_natural a A hW hW' f, cutIn_natural a A hW hW' f, Category.assoc]
  · intro W Y hW hY hWY
    simp [cutOut_tensor a A W Y hW hY hWY, cutIn_tensor a A W Y hW hY hWY]

theorem cutMap_idempotent : cutMap a A ≫ cutMap a A = cutMap a A := by
  apply a.eq_of_whiskerRight
  rw [comp_whiskerRight, cutMap_whiskerRight a A _ a.mem, Category.assoc, cutIn_cutOut_assoc]

/-- A chosen splitting of `cutMap`. -/
theorem exists_splitting : ∃ (B : C) (i : B ⟶ (a.V ⊗ A.1) ⊗ a.V') (r : _ ⟶ B),
    i ≫ r = 𝟙 B ∧ r ≫ i = cutMap a A :=
  IsIdempotentComplete.idempotents_split _ _ (cutMap_idempotent a A)

/-- The underlying object of the crossed object. -/
def obj : C :=
  (exists_splitting a A).choose

/-- Its inclusion in `(V ⊗ A) ⊗ V'`. -/
def objIn : obj a A ⟶ (a.V ⊗ A.1) ⊗ a.V' :=
  (exists_splitting a A).choose_spec.choose

/-- Its projection from `(V ⊗ A) ⊗ V'`. -/
def objOut : (a.V ⊗ A.1) ⊗ a.V' ⟶ obj a A :=
  (exists_splitting a A).choose_spec.choose_spec.choose

theorem objIn_objOut : objIn a A ≫ objOut a A = 𝟙 _ :=
  (exists_splitting a A).choose_spec.choose_spec.choose_spec.1

theorem objOut_objIn : objOut a A ≫ objIn a A = cutMap a A :=
  (exists_splitting a A).choose_spec.choose_spec.choose_spec.2

/-- The isomorphism `W ⊗ A ≅ B ⊗ W` of the crossing. -/
def objE (W : C) (hW : component k γ g W) : W ⊗ A.1 ≅ obj a A ⊗ W where
  hom := cutIn a A W hW ≫ objOut a A ▷ W
  inv := objIn a A ▷ W ≫ cutOut a A W hW
  hom_inv_id := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, objOut_objIn, cutMap_whiskerRight a A W hW,
      Category.assoc, cutIn_cutOut, Category.comp_id, cutIn_cutOut]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (cutOut a A W hW), ← cutMap_whiskerRight a A W hW,
      ← objOut_objIn, comp_whiskerRight, ← Category.assoc (objIn a A ▷ W),
      ← Category.assoc (objIn a A ▷ W), ← comp_whiskerRight (objIn a A) (objOut a A),
      objIn_objOut, id_whiskerRight, Category.id_comp, ← comp_whiskerRight, objIn_objOut,
      id_whiskerRight]

theorem objE_natural {W W' : C} (hW : component k γ g W) (hW' : component k γ g W') (f : W ⟶ W') :
    f ▷ A.1 ≫ (objE a A W' hW').hom = (objE a A W hW).hom ≫ obj a A ◁ f := by
  simp only [objE]
  rw [← Category.assoc, cutIn_natural a A hW hW' f, Category.assoc, Category.assoc,
    whisker_exchange]

theorem objE_tensor_right (W Y : C) (hW : component k γ g W) (hY : component k γ 1 Y)
    (hWY : component k γ g (W ⊗ Y)) :
    (objE a A (W ⊗ Y) hWY).hom = (α_ W Y A.1).hom ≫ W ◁ (swap A Y hY).inv ≫ (α_ W A.1 Y).inv ≫
      (objE a A W hW).hom ▷ Y ≫ (α_ (obj a A) W Y).hom := by
  simp [objE, cutIn_tensor a A W Y hW hY hWY]

/-- `X ⊗ W` has the degree of `W`, for `X` of degree `1`. -/
theorem left_mem {X W : C} (hX : component k γ 1 X) (hW : component k γ g W) :
    component k γ g (X ⊗ W) := by
  simpa using component_tensor k ss γ hX hW

/-- The morphism `(X ⊗ B) ⊗ W ⟶ (B ⊗ X) ⊗ W` that the inverse half-braiding of the crossed
object whiskers. -/
def braidFamily (X : C) (hX : component k γ 1 X) (W : C) (hW : component k γ g W) :
    (X ⊗ obj a A) ⊗ W ≅ (obj a A ⊗ X) ⊗ W :=
  α_ X (obj a A) W ≪≫ whiskerLeftIso X (objE a A W hW).symm ≪≫ (α_ X W A.1).symm ≪≫
    objE a A (X ⊗ W) (left_mem hX hW) ≪≫ (α_ (obj a A) X W).symm

theorem braidFamily_natural (X : C) (hX : component k γ 1 X) {W W' : C} (hW : component k γ g W)
    (hW' : component k γ g W') (f : W ⟶ W') :
    (X ⊗ obj a A) ◁ f ≫ (braidFamily a A X hX W' hW').hom =
      (braidFamily a A X hX W hW).hom ≫ (obj a A ⊗ X) ◁ f := by
  have hn : obj a A ◁ f ≫ (objE a A W' hW').inv = (objE a A W hW).inv ≫ f ▷ A.1 := by
    rw [Iso.comp_inv_eq, Category.assoc, objE_natural a A hW hW' f, Iso.inv_hom_id_assoc]
  simp only [braidFamily, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hn,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    reassoc_of% objE_natural a A (left_mem hX hW) (left_mem hX hW') (X ◁ f),
    associator_inv_naturality_right]

theorem braidFamily_tensor (X : C) (hX : component k γ 1 X) (W Y : C) (hW : component k γ g W)
    (hY : component k γ 1 Y) (hWY : component k γ g (W ⊗ Y)) :
    (braidFamily a A X hX (W ⊗ Y) hWY).hom = (α_ (X ⊗ obj a A) W Y).inv ≫
      (braidFamily a A X hX W hW).hom ▷ Y ≫ (α_ (obj a A ⊗ X) W Y).hom := by
  have hXW := left_mem hX hW
  have hXWY : component k γ g ((X ⊗ W) ⊗ Y) := by simpa using component_tensor k ss γ hXW hY
  have h1 : (objE a A (X ⊗ (W ⊗ Y)) (left_mem hX hWY)).hom = (α_ X W Y).inv ▷ A.1 ≫
      (objE a A ((X ⊗ W) ⊗ Y) hXWY).hom ≫ obj a A ◁ (α_ X W Y).hom := by
    rw [reassoc_of% objE_natural a A (left_mem hX hWY) hXWY (α_ X W Y).inv,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have h2 : (objE a A (W ⊗ Y) hWY).inv = (α_ (obj a A) W Y).inv ≫ (objE a A W hW).inv ▷ Y ≫
      (α_ W A.1 Y).hom ≫ W ◁ (swap A Y hY).hom ≫ (α_ W Y A.1).inv := by
    apply Iso.inv_ext
    rw [objE_tensor_right a A W Y hW hY hWY]
    simp
  simp only [braidFamily, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, h1, h2,
    objE_tensor_right a A (X ⊗ W) Y hXW hY hXWY]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (objE a A W hW).inv ▷ Y ⊗≫
        (X ⊗ W) ◁ ((swap A Y hY).hom ≫ (swap A Y hY).inv) ⊗≫
          (objE a A (X ⊗ W) hXW).hom ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The inverse half-braiding of the crossed object at `X`. -/
def objβInv (X : C) (hX : component k γ 1 X) : X ⊗ obj a A ⟶ obj a A ⊗ X :=
  a.restrict fun W hW => (braidFamily a A X hX W hW).hom

theorem objβInv_whiskerRight (X : C) (hX : component k γ 1 X) (W : C) (hW : component k γ g W) :
    objβInv a A X hX ▷ W = (braidFamily a A X hX W hW).hom :=
  (a.eq_whiskerRight (fun W hW => (braidFamily a A X hX W hW).hom)
    (fun hW hW' f => braidFamily_natural a A X hX hW hW' f)
    (fun W Y hW hY hWY => braidFamily_tensor a A X hX W Y hW hY hWY) W hW).symm

/-- The morphism the inverse of the family whiskers. -/
def objβHom (X : C) (hX : component k γ 1 X) : obj a A ⊗ X ⟶ X ⊗ obj a A :=
  a.restrict fun W hW => (braidFamily a A X hX W hW).inv

theorem objβHom_whiskerRight (X : C) (hX : component k γ 1 X) (W : C) (hW : component k γ g W) :
    objβHom a A X hX ▷ W = (braidFamily a A X hX W hW).inv := by
  refine (a.eq_whiskerRight (fun W hW => (braidFamily a A X hX W hW).inv) ?_ ?_ W hW).symm
  · intro W W' hW hW' f
    rw [Iso.comp_inv_eq, Category.assoc, braidFamily_natural a A X hX hW hW' f,
      Iso.inv_hom_id_assoc]
  · intro W Y hW hY hWY
    apply Iso.inv_ext
    rw [braidFamily_tensor a A X hX W Y hW hY hWY]
    simp [← comp_whiskerRight_assoc]

/-- The isomorphism at `X ⊗ W`, for `X` of degree `1`. -/
theorem objE_tensor_left (X W : C) (hX : component k γ 1 X) (hW : component k γ g W)
    (hXW : component k γ g (X ⊗ W)) :
    (objE a A (X ⊗ W) hXW).hom = (α_ X W A.1).hom ≫ X ◁ (objE a A W hW).hom ≫
      (α_ X (obj a A) W).inv ≫ objβInv a A X hX ▷ W ≫ (α_ (obj a A) X W).hom := by
  rw [objβInv_whiskerRight a A X hX W hW]
  simp [braidFamily]

/-- The half-braiding of the crossed object. -/
def objβ (X : C) (hX : component k γ 1 X) : obj a A ⊗ X ≅ X ⊗ obj a A where
  hom := objβHom a A X hX
  inv := objβInv a A X hX
  hom_inv_id := a.eq_of_whiskerRight (by
    rw [comp_whiskerRight, objβHom_whiskerRight a A X hX _ a.mem,
      objβInv_whiskerRight a A X hX _ a.mem, Iso.inv_hom_id, id_whiskerRight])
  inv_hom_id := a.eq_of_whiskerRight (by
    rw [comp_whiskerRight, objβHom_whiskerRight a A X hX _ a.mem,
      objβInv_whiskerRight a A X hX _ a.mem, Iso.hom_inv_id, id_whiskerRight])

theorem objβInv_natural {X X' : C} (hX : component k γ 1 X) (hX' : component k γ 1 X') (f : X ⟶ X') :
    f ▷ obj a A ≫ objβInv a A X' hX' = objβInv a A X hX ≫ obj a A ◁ f := by
  refine a.eq_of_whiskerRight ?_
  have h := objE_natural a A (left_mem hX a.mem) (left_mem hX' a.mem) (f ▷ a.V)
  rw [objE_tensor_left a A X a.V hX a.mem, objE_tensor_left a A X' a.V hX' a.mem] at h
  simp only [Category.assoc] at h
  rw [associator_naturality_left_assoc, cancel_epi, ← whisker_exchange_assoc, cancel_epi,
    associator_inv_naturality_left_assoc, cancel_epi, ← associator_naturality_middle] at h
  simp only [← Category.assoc, cancel_mono] at h
  simpa only [comp_whiskerRight] using h

theorem objβInv_tensor (X X' : C) (hX : component k γ 1 X) (hX' : component k γ 1 X')
    (h : component k γ 1 (X ⊗ X')) :
    objβInv a A (X ⊗ X') h = (α_ X X' (obj a A)).hom ≫ X ◁ objβInv a A X' hX' ≫
      (α_ X (obj a A) X').inv ≫ objβInv a A X hX ▷ X' ≫ (α_ (obj a A) X X').hom := by
  refine a.eq_of_whiskerRight ?_
  have n := objE_natural a A (left_mem h a.mem) (left_mem hX (left_mem hX' a.mem))
    (α_ X X' a.V).hom
  rw [objE_tensor_left a A (X ⊗ X') a.V h a.mem,
    objE_tensor_left a A X (X' ⊗ a.V) hX (left_mem hX' a.mem),
    objE_tensor_left a A X' a.V hX' a.mem] at n
  rw [← cancel_mono ((α_ (obj a A) (X ⊗ X') a.V).hom ≫ obj a A ◁ (α_ X X' a.V).hom),
    ← cancel_epi ((α_ (X ⊗ X') a.V A.1).hom ≫ (X ⊗ X') ◁ (objE a A a.V a.mem).hom ≫
      (α_ (X ⊗ X') (obj a A) a.V).inv)]
  simp only [Category.assoc] at n ⊢
  rw [← n]
  monoidal

/-- The translate with its reconstructed half-braiding. -/
def translate : R :=
  ⟨obj a A,
    { β := fun X => objβ a A X.obj X.property
      monoidal := fun X X' => by
        change _ ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ _
        simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
        have h := objβInv_tensor a A X.obj X'.obj X.property X'.property (X ⊗ X').property
        let b := RelativeHalfBraiding.crossTests (objβ a A X.obj X.property)
          (objβ a A X'.obj X'.property)
        have e : (objβ a A (X ⊗ X').obj (X ⊗ X').property).symm = b.symm := by
          apply Iso.ext
          simp only [b, RelativeHalfBraiding.crossTests, Iso.symm_hom, Iso.trans_inv,
            Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
          exact h
        exact congrArg Iso.inv e
      naturality := fun {X X'} f => by
        apply (cancel_epi (objβ a A X.obj X.property).inv).mp
        erw [Iso.inv_hom_id_assoc, ← Category.assoc,
          ← objβInv_natural a A X.property X'.property f.hom, Category.assoc]
        change _ ≫ (objβ a A X'.obj X'.property).inv ≫ (objβ a A X'.obj X'.property).hom = _
        rw [Iso.inv_hom_id, Category.comp_id]
        rfl }⟩

end Anchor
end CatLib.SemisimpleGrading
