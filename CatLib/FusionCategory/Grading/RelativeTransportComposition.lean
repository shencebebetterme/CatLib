/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected proofs adapted for CatLib from quantum-topology cc485809,
GCentre/Action and GCentre/Anchor.
-/
module

public import CatLib.FusionCategory.Grading.RelativeTransportOps
public import CatLib.FusionCategory.Grading.RelativeTransportComp

/-! # Coherent tensor comparisons for homogeneous translations -/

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
/-- A morphism over another at a tensor product of a crossing composed with a second one. -/
theorem pairE_comp_hom {g h : G} {A B : (RelativeCenter (component k γ 1).ι)} {c : Crossing γ h A} {d : Crossing γ h B}
    {c' : Crossing γ g c.pt} {d' : Crossing γ g d.pt} {f : A ⟶ B} {m : c.pt ⟶ d.pt}
    {m' : c'.pt ⟶ d'.pt} (H : c.IsOver d f m) (H' : c'.IsOver d' m m') (W₁ W₂ : C)
    (h₁ : component k γ g W₁) (h₂ : component k γ h W₂) :
    (pairE c c' W₁ W₂ h₁ h₂).hom ≫ m'.f ▷ (W₁ ⊗ W₂) =
      (W₁ ⊗ W₂) ◁ f.f ≫ (pairE d d' W₁ W₂ h₁ h₂).hom := by
  simp only [pairE_hom]
  calc
    _ = 𝟙 _ ⊗≫ W₁ ◁ (c.e W₂ h₂).hom ⊗≫ ((c'.e W₁ h₁).hom ≫ m'.f ▷ W₁) ▷ W₂ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W₁ ◁ ((c.e W₂ h₂).hom ≫ m.f ▷ W₂) ⊗≫ (d'.e W₁ h₁).hom ▷ W₂ ⊗≫ 𝟙 _ := by
      rw [H' W₁ h₁]; monoidal
    _ = _ := by rw [H W₂ h₂]; monoidal



/-- Composition of crossings respects morphisms that lie over morphisms. -/
theorem IsOver.map_comp {g h : G} (a : Anchor k γ g) {A B : (RelativeCenter (component k γ 1).ι)} {c : Crossing γ h A}
    {d : Crossing γ h B} {c' : Crossing γ g c.pt} {d' : Crossing γ g d.pt} {f : A ⟶ B}
    {m : c.pt ⟶ d.pt} {m' : c'.pt ⟶ d'.pt} (H : c.IsOver d f m) (H' : c'.IsOver d' m m') :
    (Crossing.comp c c' a).IsOver (Crossing.comp d d' a) f m' :=
  isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor c c' a W₁ W₂ h₁ h₂, comp_e_tensor d d' a W₁ W₂ h₁ h₂]
    exact pairE_comp_hom H H' W₁ W₂ h₁ h₂

/-- A composite of tensor products is the tensor product of the composites. -/
theorem isOver_tensor_comp {g h : G} (a : Anchor k γ g) {A B : (RelativeCenter (component k γ 1).ι)} (c : Crossing γ h A)
    (d : Crossing γ h B) (c' : Crossing γ g c.pt) (d' : Crossing γ g d.pt) :
    ((comp c c' a).tensor (comp d d' a)).IsOver (comp (c.tensor d) (c'.tensor d') a) (𝟙 _) (𝟙 _) :=
  isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor (c.tensor d) (c'.tensor d') a W₁ W₂ h₁ h₂]
    change (tensorE ((comp c c' a).e _ h12) ((comp d d' a).e _ h12)).hom ≫
        (𝟙 (c'.pt.1 ⊗ d'.pt.1)) ▷ (W₁ ⊗ W₂) =
      (W₁ ⊗ W₂) ◁ 𝟙 (A.1 ⊗ B.1) ≫ (α_ W₁ W₂ (A.1 ⊗ B.1)).hom ≫
        W₁ ◁ (tensorE (c.e W₂ h₂) (d.e W₂ h₂)).hom ≫ (α_ W₁ (c.pt.1 ⊗ d.pt.1) W₂).inv ≫
          (tensorE (c'.e W₁ h₁) (d'.e W₁ h₁)).hom ▷ W₂ ≫ (α_ (c'.pt.1 ⊗ d'.pt.1) W₁ W₂).hom
    simp only [tensorE_hom, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, comp_e_tensor c c' a W₁ W₂ h₁ h₂, comp_e_tensor d d' a W₁ W₂ h₁ h₂,
      pairE_hom]
    calc
      _ = 𝟙 _ ⊗≫ W₁ ◁ (c.e W₂ h₂).hom ▷ B.1 ⊗≫
          ((c'.e W₁ h₁).hom ▷ (W₂ ⊗ B.1) ≫ (c'.pt.1 ⊗ W₁) ◁ (d.e W₂ h₂).hom) ⊗≫
            c'.pt.1 ◁ (d'.e W₁ h₁).hom ▷ W₂ ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- A composite of unit crossings is the unit crossing. -/
theorem isOver_unit_comp {g h : G} (a : Anchor k γ g) :
    (unit γ (g * h)).IsOver (comp (unit γ h) (unit γ g) a) (𝟙 _) (𝟙 _) :=
  isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor (unit γ h) (unit γ g) a W₁ W₂ h₁ h₂]
    change (unitE (W₁ ⊗ W₂)).hom ≫ 𝟙 (𝟙_ C) ▷ (W₁ ⊗ W₂) =
      (W₁ ⊗ W₂) ◁ 𝟙 (𝟙_ C) ≫ (α_ W₁ W₂ (𝟙_ C)).hom ≫ W₁ ◁ (unitE W₂).hom ≫
        (α_ W₁ (𝟙_ C) W₂).inv ≫ (unitE W₁).hom ▷ W₂ ≫ (α_ (𝟙_ C) W₁ W₂).hom
    simp only [unitE, Iso.trans_hom, Iso.symm_hom]
    monoidal

/-- Composing with the crossing of degree `1` of the object does nothing. -/
theorem isOver_comp_one {g : G} (a : Anchor k γ g) (A : R) (c : Crossing γ g A) :
    (comp (one A) c a).IsOver (congr (mul_one g).symm c) (𝟙 A) (𝟙 c.pt) :=
  isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
    rw [comp_e_tensor (one A) c a W₁ W₂ h₁ h₂]
    simp only [pairE_hom, congr, c.tensor_right W₁ W₂ h₁ h₂, one, Iso.symm_hom]
    change _ ≫ 𝟙 c.pt.1 ▷ (W₁ ⊗ W₂) = (W₁ ⊗ W₂) ◁ 𝟙 A.1 ≫ _
    simp

/-- The two composites of three crossings agree at a triple tensor product. -/
theorem comp_comp_e {g h l : G} (ag : Anchor k γ g) (ah : Anchor k γ h) (agh : Anchor k γ (g * h))
    {A : (RelativeCenter (component k γ 1).ι)} (cl : Crossing γ l A) (ch : Crossing γ h cl.pt) (cg : Crossing γ g ch.pt)
    (W₁ W₂ W₃ : C) (h₁ : component k γ g W₁) (h₂ : component k γ h W₂) (h₃ : component k γ l W₃)
    (hL : component k γ (g * h * l) ((W₁ ⊗ W₂) ⊗ W₃))
    (hR : component k γ (g * (h * l)) ((W₁ ⊗ W₂) ⊗ W₃)) :
    ((comp cl (comp ch cg ag) agh).e _ hL).hom = ((comp (comp cl ch ah) cg ag).e _ hR).hom := by
  have h12 := component_tensor k ss γ h₁ h₂
  have h23 := component_tensor k ss γ h₂ h₃
  have hR' := component_tensor k ss γ h₁ h23
  have n := (comp (comp cl ch ah) cg ag).natural hR hR' (α_ W₁ W₂ W₃).hom
  rw [comp_e_tensor (comp cl ch ah) cg ag W₁ _ h₁ h23] at n
  change (α_ W₁ W₂ W₃).hom ▷ A.1 ≫ (α_ W₁ (W₂ ⊗ W₃) A.1).hom ≫
    W₁ ◁ ((comp cl ch ah).e (W₂ ⊗ W₃) h23).hom ≫ (α_ W₁ ch.pt.1 (W₂ ⊗ W₃)).inv ≫
      (cg.e W₁ h₁).hom ▷ (W₂ ⊗ W₃) ≫ (α_ cg.pt.1 W₁ (W₂ ⊗ W₃)).hom = _ at n
  rw [comp_e_tensor cl ch ah W₂ W₃ h₂ h₃, pairE_hom] at n
  rw [comp_e_tensor cl _ agh _ W₃ h12 h₃]
  refine (cancel_mono (cg.pt.1 ◁ (α_ W₁ W₂ W₃).hom)).1 (Eq.trans ?_ n)
  simp only [pairE_hom, comp_e_tensor ch cg ag W₁ W₂ h₁ h₂]
  calc
    _ = 𝟙 _ ⊗≫ (W₁ ⊗ W₂) ◁ (cl.e W₃ h₃).hom ⊗≫ W₁ ◁ (ch.e W₂ h₂).hom ▷ W₃ ⊗≫
        (cg.e W₁ h₁).hom ▷ W₂ ▷ W₃ ⊗≫ 𝟙 (cg.pt.1 ⊗ (W₁ ⊗ (W₂ ⊗ W₃))) := by monoidal
    _ = _ := by monoidal

omit [IsAlgClosed k] [SemisimpleMultitensorCategory k C] in
theorem _root_.CatLib.SemisimpleGrading.Anchor.eq_of_whiskerRight₃ {g h l : G}
    (a : Anchor k γ g) (b : Anchor k γ h) (c : Anchor k γ l) {P Q : C}
    {f f' : P ⟶ Q} (H : f ▷ ((a.V ⊗ b.V) ⊗ c.V) = f' ▷ ((a.V ⊗ b.V) ⊗ c.V)) : f = f' := by
  refine a.eq_of_whiskerRight (b.eq_of_whiskerRight (c.eq_of_whiskerRight ?_))
  calc f ▷ a.V ▷ b.V ▷ c.V = 𝟙 _ ⊗≫ f ▷ ((a.V ⊗ b.V) ⊗ c.V) ⊗≫ 𝟙 _ := by monoidal
    _ = f' ▷ a.V ▷ b.V ▷ c.V := by rw [H]; monoidal

variable (a : ∀ g, Anchor k γ g)

abbrev chosen (g : G) (A : R) : Crossing γ g A := ofAnchor (a g) A
abbrev family (g : G) : R ⥤ R := functor (a g)

theorem isOver_map (g : G) {A B : (RelativeCenter (component k γ 1).ι)} (f : A ⟶ B) :
    (chosen a g A).IsOver (chosen a g B) f ((family a g).map f) :=
  isOver_lift (a g) _ _ f

/-- The unit comparison of the functor of `g`. -/
def εIso (g : G) : 𝟙_ (RelativeCenter (component k γ 1).ι) ≅ (family a g).obj (𝟙_ (RelativeCenter (component k γ 1).ι)) :=
  liftIso (a g) (unit γ g) (chosen a g _) (Iso.refl _)

/-- The tensor comparison of the functor of `g`. -/
def μIso (g : G) (A B : (RelativeCenter (component k γ 1).ι)) :
    (family a g).obj A ⊗ (family a g).obj B ≅ (family a g).obj (A ⊗ B) :=
  liftIso (a g) ((chosen a g A).tensor (chosen a g B)) (chosen a g (A ⊗ B)) (Iso.refl _)

theorem isOver_εIso (g : G) :
    (unit γ g).IsOver (chosen a g _) (𝟙 _) (εIso a g).hom :=
  isOver_lift (a g) _ _ _

theorem isOver_μIso (g : G) (A B : (RelativeCenter (component k γ 1).ι)) :
    ((chosen a g A).tensor (chosen a g B)).IsOver (chosen a g (A ⊗ B)) (𝟙 _) (μIso a g A B).hom :=
  isOver_lift (a g) _ _ _

theorem isOver_id_obj (g : G) (A : R) :
    (chosen a g A).IsOver (chosen a g A) (𝟙 A) (𝟙 ((family a g).obj A)) :=
  isOver_id _

/-- The functor of `g` is monoidal. -/
def coreMonoidal (g : G) : (family a g).CoreMonoidal where
  εIso := εIso a g
  μIso := μIso a g
  μIso_hom_natural_left {X Y} f X' := by
    have h1 := ((isOver_map a g f).tensor (isOver_id_obj a g X')).comp
      (isOver_μIso a g Y X')
    have h2 := (isOver_μIso a g X X').comp (isOver_map a g (f ▷ X'))
    simp only [tensorHom_id, Category.id_comp, Category.comp_id] at h1 h2
    rw [← tensorHom_id ((family a g).map f) ((family a g).obj X')]
    exact h1.unique (a g) h2
  μIso_hom_natural_right {X Y} X' f := by
    have h1 := ((isOver_id_obj a g X').tensor (isOver_map a g f)).comp
      (isOver_μIso a g X' Y)
    have h2 := (isOver_μIso a g X' X).comp (isOver_map a g (X' ◁ f))
    simp only [id_tensorHom, Category.id_comp, Category.comp_id] at h1 h2
    rw [← id_tensorHom ((family a g).obj X') ((family a g).map f)]
    exact h1.unique (a g) h2
  associativity X Y Z := by
    have h1 := (((isOver_μIso a g X Y).tensor (isOver_id_obj a g Z)).comp
      (isOver_μIso a g (X ⊗ Y) Z)).comp (isOver_map a g (α_ X Y Z).hom)
    have h2 := ((isOver_associator (chosen a g X) (chosen a g Y) (chosen a g Z)).comp
      ((isOver_id_obj a g X).tensor (isOver_μIso a g Y Z))).comp
        (isOver_μIso a g X (Y ⊗ Z))
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] at h1 h2
    rw [← tensorHom_id (μIso a g X Y).hom, ← id_tensorHom ((family a g).obj X),
      ← Category.assoc, ← Category.assoc (α_ _ _ _).hom]
    exact h1.unique (a g) h2
  left_unitality X := by
    have h := (((isOver_εIso a g).tensor (isOver_id_obj a g X)).comp
      (isOver_μIso a g (𝟙_ _) X)).comp (isOver_map a g (λ_ X).hom)
    simp only [id_tensorHom_id, Category.id_comp] at h
    rw [← tensorHom_id (εIso a g).hom, ← Category.assoc]
    exact (isOver_leftUnitor (chosen a g X)).unique (a g) h
  right_unitality X := by
    have h := (((isOver_id_obj a g X).tensor (isOver_εIso a g)).comp
      (isOver_μIso a g X (𝟙_ _))).comp (isOver_map a g (ρ_ X).hom)
    simp only [id_tensorHom_id, Category.id_comp] at h
    rw [← id_tensorHom ((family a g).obj X), ← Category.assoc]
    exact (isOver_rightUnitor (chosen a g X)).unique (a g) h

/-- The monoidal structure of the functor of `g`. -/
@[reducible]
def monoidal (g : G) : (family a g).Monoidal :=
  (coreMonoidal a g).toMonoidal

/-- The composition isomorphism at an object. -/
def compObjIso (g h : G) (A : R) :
    (family a g).obj ((family a h).obj A) ≅ (family a (g * h)).obj A :=
  liftIso (a (g * h)) (comp (chosen a h A) (chosen a g _) (a g)) (chosen a (g * h) A) (Iso.refl A)

theorem isOver_compObjIso (g h : G) (A : R) :
    (comp (chosen a h A) (chosen a g _) (a g)).IsOver (chosen a (g * h) A) (𝟙 A) (compObjIso a g h A).hom :=
  isOver_lift (a (g * h)) _ _ _

/-- The composition isomorphism. -/
def compIso (g h : G) : family a h ⋙ family a g ≅ family a (g * h) :=
  NatIso.ofComponents (compObjIso a g h) fun {A B} f => by
    have h1 := (IsOver.map_comp (a g) (isOver_map a h f)
      (isOver_map a g ((family a h).map f))).comp (isOver_compObjIso a g h B)
    have h2 := (isOver_compObjIso a g h A).comp (isOver_map a (g * h) f)
    simp only [Category.id_comp, Category.comp_id] at h1 h2
    exact h1.unique (a (g * h)) h2

theorem compIso_monoidal (g h : G) :
    letI := monoidal a g
    letI := monoidal a h
    letI := monoidal a (g * h)
    NatTrans.IsMonoidal (compIso a g h).hom := by
  let _ := monoidal a g
  let _ := monoidal a h
  let _ := monoidal a (g * h)
  constructor
  · rw [Functor.LaxMonoidal.comp_ε]
    have h1 := (((isOver_unit_comp (a g) (h := h)).comp
      (IsOver.map_comp (a g) (isOver_id (unit γ h)) (isOver_εIso a g))).comp
        (IsOver.map_comp (a g) (isOver_εIso a h) (isOver_map a g (εIso a h).hom))).comp
          (isOver_compObjIso a g h _)
    simp only [Category.id_comp] at h1
    refine Eq.trans ?_ (h1.unique (a (g * h)) (isOver_εIso a (g * h)))
    rfl
  · intro A B
    rw [Functor.LaxMonoidal.comp_μ]
    have h1 := (((isOver_tensor_comp (a g) (chosen a h A) (chosen a h B) (chosen a g _) (chosen a g _)).comp
      (IsOver.map_comp (a g) (isOver_id ((chosen a h A).tensor (chosen a h B)))
        (isOver_μIso a g _ _))).comp
          (IsOver.map_comp (a g) (isOver_μIso a h A B)
            (isOver_map a g (μIso a h A B).hom))).comp (isOver_compObjIso a g h _)
    have h2 := ((isOver_compObjIso a g h A).tensor (isOver_compObjIso a g h B)).comp
      (isOver_μIso a (g * h) A B)
    simp only [Category.comp_id, id_tensorHom_id] at h1 h2
    refine Eq.trans ?_ (h1.unique (a (g * h)) h2)
    exact congrArg (fun t => (t ≫ _) ≫ _) (Category.id_comp _).symm

theorem compIso_assoc (g h l : G) (A : R) :
    (compIso a g h).hom.app ((family a l).obj A) ≫ (compIso a (g * h) l).hom.app A =
      (family a g).map ((compIso a h l).hom.app A) ≫ (compIso a g (h * l)).hom.app A ≫
        eqToHom (congrArg (fun m => (family a m).obj A) (mul_assoc g h l).symm) := by
  set c₁ := comp (chosen a l A) (comp (chosen a h _) (chosen a g _) (a g)) (a (g * h))
  set c₂ := comp (comp (chosen a l A) (chosen a h _) (a h)) (chosen a g _) (a g)
  have hL := (IsOver.map_comp (a (g * h)) (isOver_id (chosen a l A))
    (isOver_compObjIso a g h _)).comp (isOver_compObjIso a (g * h) l A)
  have hR := (IsOver.map_comp (a g) (isOver_compObjIso a h l A)
    (isOver_map a g (compObjIso a h l A).hom)).comp (isOver_compObjIso a g (h * l) A)
  have hE := isOver_congr (mul_assoc g h l).symm (fun m => chosen a m A)
  simp only [Category.id_comp] at hL hR
  set W := ((a g).V ⊗ (a h).V) ⊗ (a l).V
  have m₁ : component k γ (g * h * l) W :=
    component_tensor k ss γ (component_tensor k ss γ (a g).mem (a h).mem) (a l).mem
  have m₂ : component k γ (g * (h * l)) W := by rw [← mul_assoc]; exact m₁
  have e₁ := hL W m₁
  have e₂ := hR W m₂
  have e₃ := hE W m₁
  have key := comp_comp_e (a g) (a h) (a (g * h)) (chosen a l A) (chosen a h _) (chosen a g _) _ _ _
    (a g).mem (a h).mem (a l).mem m₁ m₂
  refine RelativeCenter.Hom.ext ((a g).eq_of_whiskerRight₃ (a h) (a l) ?_)
  have goalW : ((compIso a g h).hom.app ((family a l).obj A) ≫
        (compIso a (g * h) l).hom.app A).f ▷ W =
      ((family a g).map ((compIso a h l).hom.app A) ≫ (compIso a g (h * l)).hom.app A ≫
        eqToHom (congrArg (fun m => (family a m).obj A) (mul_assoc g h l).symm)).f ▷ W := by
    refine (cancel_epi (c₁.e W m₁).hom).1 ?_
    calc
      _ = W ◁ (𝟙 A : A ⟶ A).f ≫ ((chosen a (g * h * l) A).e W m₁).hom := e₁
      _ = ((chosen a (g * (h * l)) A).e W m₂).hom ≫ (eqToHom (congrArg (fun m => (chosen a m A).pt)
            (mul_assoc g h l).symm)).f ▷ W := e₃.symm
      _ = (c₁.e W m₁).hom ≫ ((family a g).map ((compIso a h l).hom.app A) ≫
            (compIso a g (h * l)).hom.app A).f ▷ W ≫ (eqToHom (congrArg (fun m => (chosen a m A).pt)
              (mul_assoc g h l).symm)).f ▷ W := by
          rw [show (c₁.e W m₁).hom = (c₂.e W m₂).hom from key]
          refine Eq.trans ?_ (Category.assoc _ _ _)
          refine congrArg (· ≫ _) ?_
          refine Eq.trans ?_ e₂.symm
          simp
      _ = _ := by
          simp only [comp_f, comp_whiskerRight]
          exact congrArg _ (Category.assoc _ _ _)
  exact goalW

/-- A morphism lies over itself for the crossings of degree `1` by the half-braidings. -/
theorem isOver_one {A B : (RelativeCenter (component k γ 1).ι)} (f : A ⟶ B) : (one A).IsOver (one B) f f := fun W hW => by
  change (swap A W hW).inv ≫ f.f ▷ W = W ◁ f.f ≫ (swap B W hW).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, eq_comm, Iso.comp_inv_eq]
  exact (f.comm ⟨W,hW⟩).symm

/-- The unit element acts as the identity, by the half-braidings. -/
def oneIso : family a 1 ≅ 𝟭 (RelativeCenter (component k γ 1).ι) :=
  NatIso.ofComponents (fun A => liftIso (a 1) (chosen a 1 A) (one A) (Iso.refl A)) fun {A B} f => by
    have h1 := (isOver_map a 1 f).comp (isOver_lift (a 1) (chosen a 1 B) (one B) (𝟙 B))
    have h2 := (isOver_lift (a 1) (chosen a 1 A) (one A) (𝟙 A)).comp (isOver_one f)
    simp only [Category.id_comp, Category.comp_id] at h1 h2
    exact h1.unique (a 1) h2

end Crossing
end CatLib.SemisimpleGrading
