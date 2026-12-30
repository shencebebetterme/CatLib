/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected proofs adapted for CatLib from quantum-topology cc485809,
GCentre/Structure.
-/
module

public import CatLib.FusionCategory.Grading.RelativeTransportAction

/-! # Crossed braiding of a graded center in arbitrary rank -/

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

namespace Crossing
/-- The isomorphism of a crossing at a homogeneous object commutes with the half-braidings. -/
theorem e_comm {g : G} {Y : R} (c : Crossing γ g Y) (X : R)
    (hX : component k γ g X.1) (U : C) (hU : component k γ 1 U) :
    (c.e X.1 hX).hom ▷ U ≫ (swap (c.pt ⊗ X) U hU).hom =
      (swap (X ⊗ Y) U hU).hom ≫ U ◁ (c.e X.1 hX).hom := by
  have hUX : component k γ g (U ⊗ X.1) := by simpa using component_tensor k ss γ hU hX
  have hXU : component k γ g (X.1 ⊗ U) := by simpa using component_tensor k ss γ hX hU
  have key : U ◁ (c.e X.1 hX).hom ≫ ((α_ U c.pt.1 X.1).inv ≫ (swap c.pt U hU).inv ▷ X.1 ≫
      (α_ c.pt.1 U X.1).hom ≫ c.pt.1 ◁ (swap X U hU).inv ≫ (α_ c.pt.1 X.1 U).inv) =
      ((α_ U X.1 Y.1).inv ≫ (swap X U hU).inv ▷ Y.1 ≫ (α_ X.1 U Y.1).hom ≫
        X.1 ◁ (swap Y U hU).inv ≫ (α_ X.1 Y.1 U).inv) ≫ (c.e X.1 hX).hom ▷ U := by
    calc
      _ = (α_ U X.1 Y.1).inv ≫ ((c.e (U ⊗ X.1) hUX).hom ≫ c.pt.1 ◁ (swap X U hU).inv) ≫
          (α_ c.pt.1 X.1 U).inv := by
        rw [c.tensor_left U X.1 hU hX hUX]; monoidal
      _ = (α_ U X.1 Y.1).inv ≫ ((swap X U hU).inv ▷ Y.1 ≫ (c.e (X.1 ⊗ U) hXU).hom) ≫
          (α_ c.pt.1 X.1 U).inv := by
        rw [c.natural hUX hXU]
      _ = _ := by
        rw [c.tensor_right X.1 U hX hU hXU]; monoidal
  have h : U ◁ (c.e X.1 hX).hom ≫ (swap (c.pt ⊗ X) U hU).inv =
      (swap (X ⊗ Y) U hU).inv ≫ (c.e X.1 hX).hom ▷ U := by
    rw [tensor_inv, tensor_inv]
    exact key
  refine (cancel_epi (swap (X ⊗ Y) U hU).inv).1 ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id _))).trans ?_
  exact (Category.comp_id _).trans (((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (Iso.inv_hom_id _).symm)).trans (Category.assoc _ _ _))

/-- The crossed braiding of the `G`-centre: the isomorphism of a crossing at a homogeneous
object. -/
def braiding {g : G} {Y : R} (c : Crossing γ g Y) (X : R)
    (hX : component k γ g X.1) : X ⊗ Y ≅ c.pt ⊗ X :=
  RelativeCenter.isoMk (c.e X.1 hX) fun U => e_comm c X hX U.obj U.property

/-- The underlying morphism of the crossed braiding. -/
theorem braiding_hom_f {g : G} {Y : R} (c : Crossing γ g Y) (X : R)
    (hX : component k γ g X.1) : (braiding c X hX).hom.f = (c.e X.1 hX).hom :=
  rfl

/-- Whiskering the underlying morphism of an identity does nothing. -/
theorem whiskerLeft_id_f_comp (W : C) (A : R) {Q : C} (f : W ⊗ A.1 ⟶ Q) :
    W ◁ (𝟙 A : A ⟶ A).f ≫ f = f := by
  rw [id_f, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable (a : ∀ g, Anchor k γ g)

theorem isOver_inv {g : G} {A : R} {c d : Crossing γ g A} {u : c.pt ≅ d.pt}
    (h : c.IsOver d (𝟙 A) u.hom) : d.IsOver c (𝟙 A) u.inv := by
  intro W hW
  have e := h W hW
  rw [whiskerLeft_id_f_comp] at e
  have eq : u.hom.f ≫ u.inv.f = 𝟙 _ := congrArg RelativeCenter.Hom.f u.hom_inv_id
  rw [← e, Category.assoc, ← comp_whiskerRight, eq, id_whiskerRight, Category.comp_id,
    whiskerLeft_id_f_comp]

/-- The crossings at a tensor product, followed by the inverse tensor comparison. -/
theorem e_δ (g : G) (W : C) (hW : component k γ g W) (A B : R) :
    ((chosen a g (A ⊗ B)).e W hW).hom ≫ (μIso a g A B).inv.f ▷ W =
      (tensorE ((chosen a g A).e W hW) ((chosen a g B).e W hW)).hom := by
  have h := (isOver_inv (isOver_μIso a g A B)) W hW
  exact h.trans (whiskerLeft_id_f_comp W (A ⊗ B) _)

/-- The crossing at a tensor product, followed by the inverse composition isomorphism. -/
theorem e_compInv (g h : G) (W₁ W₂ : C) (h₁ : component k γ g W₁) (h₂ : component k γ h W₂)
    (h12 : component k γ (g * h) (W₁ ⊗ W₂)) (A : R) :
    ((chosen a (g * h) A).e (W₁ ⊗ W₂) h12).hom ≫ (compObjIso a g h A).inv.f ▷ (W₁ ⊗ W₂) =
      (pairE (chosen a h A) (chosen a g _) W₁ W₂ h₁ h₂).hom := by
  have H := (isOver_inv (isOver_compObjIso a g h A)) (W₁ ⊗ W₂) h12
  exact (H.trans (whiskerLeft_id_f_comp (W₁ ⊗ W₂) A _)).trans
    (comp_e_tensor (chosen a h A) (chosen a g _) (a g) W₁ W₂ h₁ h₂ h12)

/-- The two ways of crossing a tensor product by an element agree. -/
theorem crossing_exchange {g h g' g'' : G} {X Y : R} (cX : Crossing γ g X)
    {c₁ : Crossing γ h Y} {c₂ : Crossing γ g c₁.pt} {c₁' : Crossing γ g Y}
    {c₂' : Crossing γ g' c₁'.pt} (d : Crossing γ g'' Y) (θ : c₂.pt.1 ⟶ d.pt.1)
    (θ' : c₂'.pt.1 ⟶ d.pt.1) (V : C) (hV : component k γ g V) (hX : component k γ h X.1)
    (hT : component k γ g' cX.pt.1) (hl : component k γ g'' (V ⊗ X.1))
    (hr : component k γ g'' (cX.pt.1 ⊗ V))
    (H : (pairE c₁ c₂ V X.1 hV hX).hom ≫ θ ▷ (V ⊗ X.1) = (d.e _ hl).hom)
    (H' : (pairE c₁' c₂' cX.pt.1 V hT hV).hom ≫ θ' ▷ (cX.pt.1 ⊗ V) = (d.e _ hr).hom) :
    V ◁ (c₁.e X.1 hX).hom ≫ (tensorE (c₂.e V hV) (cX.e V hV)).hom ≫ θ ▷ cX.pt.1 ▷ V =
      (tensorE (cX.e V hV) (c₁'.e V hV)).hom ≫ (c₂'.e cX.pt.1 hT).hom ▷ V ≫
        θ' ▷ cX.pt.1 ▷ V := by
  simp only [tensorE_hom]
  simp only [pairE_hom] at H H'
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (c₁.e X.1 hX).hom ⊗≫ (c₂.e V hV).hom ▷ X.1 ⊗≫
        (c₂.pt.1 ◁ (cX.e V hV).hom ≫ θ ▷ (cX.pt.1 ⊗ V)) ⊗≫ 𝟙 _ := by monoidal
    _ = (α_ V X.1 Y.1).inv ≫ (((α_ V X.1 Y.1).hom ≫ V ◁ (c₁.e X.1 hX).hom ≫
          (α_ V c₁.pt.1 X.1).inv ≫ (c₂.e V hV).hom ▷ X.1 ≫ (α_ c₂.pt.1 V X.1).hom) ≫
            θ ▷ (V ⊗ X.1)) ≫ d.pt.1 ◁ (cX.e V hV).hom ≫ (α_ d.pt.1 cX.pt.1 V).inv := by
      rw [whisker_exchange θ]; monoidal
    _ = (α_ V X.1 Y.1).inv ≫ ((cX.e V hV).hom ▷ Y.1 ≫ (d.e _ hr).hom) ≫
          (α_ d.pt.1 cX.pt.1 V).inv := by
      rw [H, d.natural hl hr]; monoidal
    _ = _ := by
      rw [← H']; monoidal

/-- The crossed braiding for the chosen component tests. -/
def cross {g : G} {X : R} (hx : component k γ g X.1) (Y : R) :
    X ⊗ Y ≅ (family a g).obj Y ⊗ X :=
  braiding (chosen a g Y) X hx

theorem naturality_left {g : G} {X X' : R} (hx : component k γ g X.1)
    (hx' : component k γ g X'.1) (f : X ⟶ X') (Y : R) :
    f ▷ Y ≫ (cross a hx' Y).hom = (cross a hx Y).hom ≫ (family a g).obj Y ◁ f :=
  RelativeCenter.Hom.ext ((chosen a g Y).natural hx hx' f.f)

theorem naturality_right {g : G} {X Y Y' : R} (hx : component k γ g X.1) (f : Y ⟶ Y') :
    X ◁ f ≫ (cross a hx Y').hom = (cross a hx Y).hom ≫ (family a g).map f ▷ X :=
  RelativeCenter.Hom.ext ((isOver_map a g f) X.1 hx).symm

theorem hexagon_forward (g : G) (X : R) (hX : component k γ g X.1) (Y Z : R) :
    (α_ X Y Z).hom ≫ (cross a hX (Y ⊗ Z)).hom ≫ (μIso a g Y Z).inv ▷ X ≫
      (α_ ((family a g).obj Y) ((family a g).obj Z) X).hom =
    (cross a hX Y).hom ▷ Z ≫ (α_ ((family a g).obj Y) X Z).hom ≫
      (family a g).obj Y ◁ (cross a hX Z).hom := by
    refine RelativeCenter.Hom.ext ?_
    change (α_ X.1 Y.1 Z.1).hom ≫ ((chosen a g (Y ⊗ Z)).e X.1 hX).hom ≫
        (μIso a g Y Z).inv.f ▷ X.1 ≫ (α_ (chosen a g Y).pt.1 (chosen a g Z).pt.1 X.1).hom =
      ((chosen a g Y).e X.1 hX).hom ▷ Z.1 ≫ (α_ (chosen a g Y).pt.1 X.1 Z.1).hom ≫
        (chosen a g Y).pt.1 ◁ ((chosen a g Z).e X.1 hX).hom
    refine (congrArg ((α_ X.1 Y.1 Z.1).hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (α_ (chosen a g Y).pt.1 (chosen a g Z).pt.1 X.1).hom) (e_δ a g X.1 hX Y Z)))).trans ?_
    simp only [tensorE_hom]
    monoidal

theorem hexagon_reverse (g h : G) (X Y : R) (hX : component k γ g X.1)
    (hY : component k γ h Y.1) (Z : R) :
    (α_ X Y Z).inv ≫ (cross a (X := X ⊗ Y) (component_tensor k ss γ hX hY) Z).hom ≫
      (compObjIso a g h Z).inv ▷ (X ⊗ Y) ≫ (α_ ((family a g).obj ((family a h).obj Z)) X Y).inv =
    X ◁ (cross a hY Z).hom ≫ (α_ X ((family a h).obj Z) Y).inv ≫
      (cross a hX ((family a h).obj Z)).hom ▷ Y := by
    refine RelativeCenter.Hom.ext ?_
    change (α_ X.1 Y.1 Z.1).inv ≫ ((chosen a (g * h) Z).e (X.1 ⊗ Y.1) _).hom ≫
        (compObjIso a g h Z).inv.f ▷ (X.1 ⊗ Y.1) ≫
          (α_ (chosen a g (chosen a h Z).pt).pt.1 X.1 Y.1).inv =
      X.1 ◁ ((chosen a h Z).e Y.1 hY).hom ≫ (α_ X.1 (chosen a h Z).pt.1 Y.1).inv ≫
        ((chosen a g (chosen a h Z).pt).e X.1 hX).hom ▷ Y.1
    refine (congrArg ((α_ X.1 Y.1 Z.1).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (α_ (chosen a g (chosen a h Z).pt).pt.1 X.1 Y.1).inv)
        (e_compInv a g h X.1 Y.1 hX hY (component_tensor k ss γ hX hY) Z)))).trans ?_
    change (α_ X.1 Y.1 Z.1).inv ≫ ((α_ X.1 Y.1 Z.1).hom ≫ X.1 ◁ ((chosen a h Z).e Y.1 hY).hom ≫
      (α_ X.1 (chosen a h Z).pt.1 Y.1).inv ≫ ((chosen a g (chosen a h Z).pt).e X.1 hX).hom ▷ Y.1 ≫
        (α_ (chosen a g (chosen a h Z).pt).pt.1 X.1 Y.1).hom) ≫
          (α_ (chosen a g (chosen a h Z).pt).pt.1 X.1 Y.1).inv = _
    monoidal


theorem unit_right (g : G) (X : R) (hX : component k γ g X.1) :
    (cross a hX (𝟙_ R)).hom ≫ (εIso a g).inv ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  have h := isOver_inv (isOver_εIso a g) X.1 hX
  exact RelativeCenter.Hom.ext (h.trans (whiskerLeft_id_f_comp _ _ _))

theorem unit_left (Y : R) :
    (cross a (X := 𝟙_ R) (g := 1) (neutralMonoidal k γ).prop_unit Y).hom ≫
      (oneIso a).hom.app Y ▷ (𝟙_ R) = (λ_ Y).hom ≫ (ρ_ Y).inv := by
  have hu : component k γ 1 (𝟙_ C) := (component k γ 1).prop_unit
  have h := (isOver_oneIso a Y (𝟙_ C) hu).trans (whiskerLeft_id_f_comp _ _ _)
  apply RelativeCenter.Hom.ext
  refine h.trans ?_
  change (swap Y (𝟙_ C) hu).inv = (λ_ Y.1).hom ≫ (ρ_ Y.1).inv
  apply Iso.inv_ext
  have t := Y.2.unit
  change (swap Y (𝟙_ C) hu).hom ≫ 𝟙 _ ▷ Y.1 = Y.1 ◁ 𝟙 _ ≫ _ at t
  rw [id_whiskerRight, Category.comp_id, whiskerLeft_id, Category.id_comp] at t
  rw [t, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- Equivariance, with both orders of translation compared to the same product. -/
theorem equivariance (g h : G) (X : R) (hX : component k γ h X.1) (Y : R) :
    (family a g).map (cross a hX Y).hom ≫ (μIso a g ((family a h).obj Y) X).inv ≫
      (compObjIso a g h Y).hom ▷ (family a g).obj X =
    (μIso a g X Y).inv ≫
      (cross a (X := (family a g).obj X) (degree (a g) hX) ((family a g).obj Y)).hom ≫
      ((compObjIso a (g * h * g⁻¹) g Y).hom ≫
        eqToHom (congrArg (fun m => (chosen a m Y).pt) (inv_mul_cancel_right (g*h) g))) ▷
        (family a g).obj X := by
    refine RelativeCenter.Hom.ext ((a g).eq_of_whiskerRight ?_)
    have hT : component k γ (g * h * g⁻¹) (chosen a g X).pt.1 :=
      degree (a g) hX
    have hl : component k γ (g * h) ((a g).V ⊗ X.1) := component_tensor k ss γ (a g).mem hX
    have hr' : component k γ (g * h * g⁻¹ * g) ((chosen a g X).pt.1 ⊗ (a g).V) :=
      component_tensor k ss γ hT (a g).mem
    have hr : component k γ (g * h) ((chosen a g X).pt.1 ⊗ (a g).V) := by simpa using hr'
    let θ' : (chosen a (g * h * g⁻¹) (chosen a g Y).pt).pt ⟶ (chosen a (g * h) Y).pt :=
      (compObjIso a (g * h * g⁻¹) g Y).hom ≫
        eqToHom (congrArg (fun m => (chosen a m Y).pt) (inv_mul_cancel_right (g * h) g))
    have H : (pairE (chosen a h Y) (chosen a g _) (a g).V X.1 (a g).mem hX).hom ≫
        (compObjIso a g h Y).hom.f ▷ ((a g).V ⊗ X.1) = ((chosen a (g * h) Y).e _ hl).hom := by
      rw [← comp_e_tensor (chosen a h Y) (chosen a g _) (a g) _ _ (a g).mem hX hl]
      exact (isOver_compObjIso a g h Y _ hl).trans (whiskerLeft_id_f_comp _ Y _)
    have H' : (pairE (chosen a g Y) (chosen a (g * h * g⁻¹) _) (chosen a g X).pt.1 (a g).V hT (a g).mem).hom ≫
        θ'.f ▷ ((chosen a g X).pt.1 ⊗ (a g).V) = ((chosen a (g * h) Y).e _ hr).hom := by
      rw [← comp_e_tensor (chosen a g Y) (chosen a (g * h * g⁻¹) _) (a (g * h * g⁻¹)) _ _ hT (a g).mem hr']
      have h1 := isOver_compObjIso a (g * h * g⁻¹) g Y _ hr'
      have h2 := isOver_congr (inv_mul_cancel_right (g * h) g) (fun m => chosen a m Y) _ hr
      change _ ≫ ((compObjIso a (g * h * g⁻¹) g Y).hom.f ≫ (eqToHom (congrArg
        (fun m => (chosen a m Y).pt) (inv_mul_cancel_right (g * h) g))).f) ▷ _ = _
      refine (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
      refine (congrArg (· ≫ _) (whiskerLeft_id_f_comp _ Y _)).trans ?_
      exact h2.trans (whiskerLeft_id_f_comp _ Y _)
    have key := crossing_exchange (chosen a g X) (chosen a (g * h) Y) (compObjIso a g h Y).hom.f θ'.f
      (a g).V (a g).mem hX hT hl hr H H'
    refine (cancel_epi ((chosen a g (X ⊗ Y)).e (a g).V (a g).mem).hom).1 ?_
    have h1 := isOver_map a g (braiding (chosen a h Y) X hX).hom (a g).V (a g).mem
    have h2 := e_δ a g (a g).V (a g).mem ((chosen a h Y).pt) X
    have h3 := e_δ a g (a g).V (a g).mem X Y
    simp only [comp_f, comp_whiskerRight]
    refine Eq.trans ?_ (Eq.trans key ?_)
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)
    · refine Eq.trans (congrArg (· ≫ _) h3.symm) ((Category.assoc _ _ _).trans ?_)
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
      exact (congrArg (· ▷ (a g).V) (comp_whiskerRight _ _ _)).trans (comp_whiskerRight _ _ _)

end Crossing
end CatLib.SemisimpleGrading
