/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:22:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeligneFlip
public import Mathlib.Data.ZMod.Basic

/-! # The tensor action exchanging two Deligne factors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory CategoricalGroupAction Functor.LaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

abbrev Two := Multiplicative (ZMod 2)
def flipBit : Two := Multiplicative.ofAdd 1

theorem alternatives (g : Two) : g = 1 ∨ g = flipBit := by
  revert g
  decide

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
local notation "Q" => Mat_ (LinearTensorProduct k C C)

def step (g : Two) : Q ⥤ Q := if g = 1 then 𝟭 _ else swap k C

theorem stepObj (g h : Two) (X : Q) :
    (step k C (g*h)).obj X = (step k C g).obj ((step k C h).obj X) := by
  rcases alternatives g with rfl | rfl <;> rcases alternatives h with rfl | rfl <;> rfl

theorem stepMap (g h : Two) {X Y : Q} (f : X ⟶ Y) :
    (step k C (g*h)).map f ≫ eqToHom (stepObj k C g h Y) =
      eqToHom (stepObj k C g h X) ≫ (step k C g).map ((step k C h).map f) := by
  rcases alternatives g with rfl | rfl <;> rcases alternatives h with rfl | rfl
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · exact (Category.comp_id ((swap k C).map f)).trans (Category.id_comp _).symm
  · exact (Category.comp_id ((swap k C).map f)).trans (Category.id_comp _).symm
  · change f ≫ 𝟙 _ = 𝟙 _ ≫ (swap k C).map ((swap k C).map f)
    rw [swap_twice,Category.comp_id,Category.id_comp]

@[instance_reducible] def action : CategoricalGroupAction Two Q where
  actionObj a X := (step k C a.as).obj X
  actionHomLeft f X := eqToHom (congrArg (fun g => (step k C g).obj X) (Discrete.eq_of_hom f))
  actionHomRight a {_ _} f := (step k C a.as).map f
  actionAssocIso a b X := eqToIso (stepObj k C a.as b.as X)
  actionUnitIso X := Iso.refl _
  actionHom_def _ _ := rfl
  actionHomRight_id a X := (step k C a.as).map_id X
  id_actionHomLeft _ _ := rfl
  actionHom_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ _ _ _ i j f g
    obtain rfl : a = b := Discrete.eq_of_hom i
    obtain rfl : a = c := Discrete.eq_of_hom j
    change 𝟙 _ ≫ (step k C a).map (f ≫ g) = (𝟙 _ ≫ _) ≫ 𝟙 _ ≫ _
    simp
  actionAssocIso_hom_naturality := by
    rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ ⟨b'⟩ X Y i j f
    obtain rfl : a = a' := Discrete.eq_of_hom i
    obtain rfl : b = b' := Discrete.eq_of_hom j
    change (𝟙 _ ≫ (step k C (a*b)).map f) ≫ _ =
      _ ≫ 𝟙 _ ≫ (step k C a).map (𝟙 _ ≫ (step k C b).map f)
    simp only [Category.id_comp]
    exact stepMap k C a b f
  actionUnitIso_hom_naturality f := (Category.id_comp f).trans (Category.comp_id f).symm
  whiskerLeft_actionHomLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨b'⟩ i X
    obtain rfl : b = b' := Discrete.eq_of_hom i
    change 𝟙 _ = _ ≫ (step k C a).map (𝟙 _) ≫ _
    simp
  whiskerRight_actionHomLeft := by
    rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ i X
    obtain rfl : a = a' := Discrete.eq_of_hom i
    change 𝟙 _ = _ ≫ 𝟙 _ ≫ _
    simp
  associator_actionHom a b c X := by
    simp only [eqToIso.hom,eqToHom_map,eqToHom_trans]
  leftUnitor_actionHom a X := by simp only [eqToIso.hom,Iso.refl_hom,Category.comp_id]
  rightUnitor_actionHom a X := by
    simp only [eqToIso.hom,Iso.refl_hom]
    rw [(step k C a.as).map_id,Category.comp_id]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

instance (g : Two) : (step k C g).Monoidal := by
  unfold step
  split <;> infer_instance

instance (g : Two) : (step k C g).Linear k := by
  unfold step
  split <;> infer_instance

attribute [local instance] action

theorem comparison (g h : Two) :
    letI (a : Two) : (act Q a).Monoidal := inferInstanceAs (step k C a).Monoidal
    (mulIso Q g h).hom.IsMonoidal := by
  let (a : Two) : (act Q a).Monoidal := inferInstanceAs (step k C a).Monoidal
  constructor
  · change (ε (step k C g) ≫ (step k C g).map (ε (step k C h))) ≫
      eqToHom (stepObj k C g h _).symm = ε (step k C (g*h))
    rcases alternatives g with rfl | rfl <;> rcases alternatives h with rfl | rfl
    · change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp
    · change (𝟙 _ ≫ ε (swap k C)) ≫ 𝟙 _ = ε (swap k C); simp
    · change (ε (swap k C) ≫ (swap k C).map (𝟙 _)) ≫ 𝟙 _ = ε (swap k C); simp
    · change (ε (swap k C) ≫ (swap k C).map (ε (swap k C))) ≫ 𝟙 _ = 𝟙 _
      simp [swap_unit]
  · intro X Y
    change (μ (step k C g) _ _ ≫ (step k C g).map (μ (step k C h) X Y)) ≫
      eqToHom (stepObj k C g h _).symm =
      (eqToHom (stepObj k C g h X).symm ⊗ₘ eqToHom (stepObj k C g h Y).symm) ≫ μ (step k C (g*h)) X Y
    rcases alternatives g with rfl | rfl <;> rcases alternatives h with rfl | rfl
    · change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _; simp
    · change (𝟙 _ ≫ μ (swap k C) X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (swap k C) X Y; simp
    · change (μ (swap k C) X Y ≫ (swap k C).map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (swap k C) X Y
      simp
    · change (μ (swap k C) _ _ ≫ (swap k C).map (μ (swap k C) X Y)) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
      simp [swap_tensor]

theorem unitComparison :
    letI (a : Two) : (act Q a).Monoidal := inferInstanceAs (step k C a).Monoidal
    (oneIso Two Q).hom.IsMonoidal := by
  let (a : Two) : (act Q a).Monoidal := inferInstanceAs (step k C a).Monoidal
  constructor
  · change 𝟙 (𝟙_ Q) ≫ 𝟙 _ = 𝟙 _; simp
  · intro X Y
    change 𝟙 (X ⊗ Y) ≫ 𝟙 _ = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _
    simp

@[instance_reducible] def tensorAction : TensorGroupAction k Two Q where
  monoidal g := inferInstanceAs (step k C g).Monoidal
  linear g := inferInstanceAs ((step k C g).Linear k)
  mul_monoidal := comparison k C
  one_monoidal := unitComparison k C

end CatLib.Frobenius.DeligneExchange
