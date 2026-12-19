/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:05:10 +08:00
-/
module

public import CatLib.TensorCategory.Center.CanonicalCharacter
public import CatLib.FusionCategory.Center.InducedModuleEquivalence

/-! # The crossing on central objects induced by a trivial lift -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd.Inner
open CategoryTheory MonoidalCategory Limits Category
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
    (K : C ⥤ C) [K.Monoidal] (w : Center.forget C ≅ Center.forget C ⋙ K)
    [w.hom.IsMonoidal] (m : C)

def cross (Z : Center C) : K.obj Z.1 ⊗ m ≅ m ⊗ Z.1 :=
  whiskerRightIso (w.symm.app Z) m ≪≫ Z.2.β m

def Compatible {Z W : Center C} (f : Z.1 ⟶ W.1) : Prop :=
  K.map f ▷ m ≫ (cross K w m W).hom = (cross K w m Z).hom ≫ m ◁ f

omit [K.Monoidal] [w.hom.IsMonoidal] in
theorem central {Z W : Center C} (g : Z ⟶ W) :
    Compatible K w m (Z := Z) (W := W) g.f := by
  have h : K.map g.f ≫ w.inv.app W = w.inv.app Z ≫ g.f := w.inv.naturality g
  change _ ≫ w.inv.app W ▷ m ≫ _ = (w.inv.app Z ▷ m ≫ _) ≫ _
  rw [← comp_whiskerRight_assoc,h,comp_whiskerRight,assoc,g.comm,assoc]

theorem cross_unit :
    (cross K w m (𝟙_ (Center C))).hom ≫ (ρ_ m).hom = η K ▷ m ≫ (λ_ m).hom := by
  have e := NatTrans.IsMonoidal.unit (τ := w.inv)
  change (ε K ≫ K.map (𝟙 _)) ≫ w.inv.app (𝟙_ (Center C)) = 𝟙 _ at e
  rw [K.map_id,comp_id] at e
  have a : w.inv.app (𝟙_ (Center C)) = η K := (cancel_epi (ε K)).mp
    (e.trans (Functor.Monoidal.ε_η K).symm)
  change (w.inv.app (𝟙_ (Center C)) ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv) ≫ _ = _
  rw [a,assoc,assoc,Iso.inv_hom_id,comp_id]

theorem cross_tensor (Z W : Center C) :
    μ K Z.1 W.1 ▷ m ≫ (cross K w m (Z ⊗ W)).hom =
      (α_ _ _ _).hom ≫ K.obj Z.1 ◁ (cross K w m W).hom ≫ (α_ _ _ _).inv ≫
        (cross K w m Z).hom ▷ W.1 ≫ (α_ _ _ _).hom := by
  have e := NatTrans.IsMonoidal.tensor (τ := w.inv) Z W
  change (μ K Z.1 W.1 ≫ K.map (𝟙 _)) ≫ w.inv.app (Z ⊗ W) =
    (w.inv.app Z ⊗ₘ w.inv.app W) ≫ 𝟙 _ at e
  rw [K.map_id,comp_id,comp_id] at e
  change _ ≫ w.inv.app (Z ⊗ W) ▷ m ≫ ((Z ⊗ W).2.β m).hom = _
  rw [← comp_whiskerRight_assoc,e]
  change _ ≫ (α_ Z.1 W.1 m).hom ≫ Z.1 ◁ (W.2.β m).hom ≫ (α_ _ _ _).inv ≫
    (Z.2.β m).hom ▷ W.1 ≫ (α_ _ _ _).hom = _
  dsimp only [cross,Iso.trans_hom,whiskerRightIso_hom,Iso.symm_hom,Iso.app_hom]
  erw [tensorHom_def',comp_whiskerRight,assoc,associator_naturality_left_assoc,
    ← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    associator_naturality_middle_assoc,whiskerLeft_comp,comp_whiskerRight,assoc,assoc]
  rfl
omit [K.Monoidal] [w.hom.IsMonoidal] in
theorem comp {X Y Z : Center C} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1}
    (hf : Compatible K w m (Z := X) (W := Y) f)
    (hg : Compatible K w m (Z := Y) (W := Z) g) :
    Compatible K w m (Z := X) (W := Z) (f ≫ g) := by
  unfold Compatible at *
  rw [K.map_comp,comp_whiskerRight,assoc,hg,← assoc,hf,assoc,whiskerLeft_comp]

theorem whisker (X : Center C) {Y Z : Center C} {f : Y.1 ⟶ Z.1}
    (hf : Compatible K w m (Z := Y) (W := Z) f) :
    Compatible K w m (Z := X ⊗ Y) (W := X ⊗ Z) (X.1 ◁ f) := by
  unfold Compatible at *
  apply (cancel_epi (μ K X.1 Y.1 ▷ m)).mp
  erw [← comp_whiskerRight_assoc,← μ_natural_right,comp_whiskerRight,assoc,
    cross_tensor,← assoc (μ K X.1 Y.1 ▷ m),cross_tensor,
    associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,hf,
    whiskerLeft_comp,assoc,associator_inv_naturality_right_assoc,whisker_exchange_assoc,
    associator_naturality_right]
  simp only [assoc]

variable [RightRigidCategory (Center C)] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => I.obj (𝟙_ C)

/-- Every map between underlying objects factors through the counit at the unit. -/
theorem factor (Z W : Center C) (f : Z.1 ⟶ W.1) :
    ∃ g : Z ⟶ W ⊗ (A), g.f ≫ W.1 ◁ a.counit.app (𝟙_ C) ≫ (ρ_ W.1).hom = f := by
  let e := ModuleInternalHom.lineator (TensorFunctor.unitInternalHom a) W (𝟙_ C)
  let u := a.homEquiv Z (W.1 ⊗ 𝟙_ C) (f ≫ (ρ_ W.1).inv)
  refine ⟨u ≫ e.inv,?_⟩
  have h : e.hom.f ≫ a.counit.app (W.1 ⊗ 𝟙_ C) =
      W.1 ◁ a.counit.app (𝟙_ C) := FusionCenter.inducedLineator_counit a W _
  have l : u.f ≫ a.counit.app (W.1 ⊗ 𝟙_ C) = f ≫ (ρ_ W.1).inv :=
    (a.homEquiv Z _).symm_apply_apply _
  rw [← h,← assoc,← assoc]
  have q := congrArg (Center.forget C).map (show (u ≫ e.inv) ≫ e.hom = u by simp)
  change (u ≫ e.inv).f ≫ e.hom.f = u.f at q
  erw [q,l,assoc,Iso.inv_hom_id,comp_id]

theorem all_maps
    (h : ((A).2.β m).hom ≫ m ◁ a.counit.app (𝟙_ C) ≫ (ρ_ m).hom =
        (w.hom.app (A) ≫ K.map (a.counit.app (𝟙_ C)) ≫ η K) ▷ m ≫ (λ_ m).hom)
    (Z W : Center C) (f : Z.1 ⟶ W.1) :
    Compatible K w m (Z := Z) (W := W) f := by
  have c : Compatible K w m (Z := A) (W := 𝟙_ (Center C)) (a.counit.app (𝟙_ C)) := by
    unfold Compatible
    apply (cancel_mono (ρ_ m).hom).mp
    rw [assoc,cross_unit,assoc]
    change _ = (w.inv.app (A) ▷ m ≫ _) ≫ _
    erw [assoc,h,← comp_whiskerRight_assoc (w.inv.app (A)),← assoc (w.inv.app _),Iso.inv_hom_id_app,
      id_comp,comp_whiskerRight,assoc]
  obtain ⟨g,rfl⟩ := factor a Z W f
  exact comp K w m (central K w m g)
    (comp K w m (whisker K w m W c) (central K w m (ρ_ W).hom))

end CatLib.CentralEnd.Inner
