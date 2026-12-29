/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:22:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeligneFlip
public import CatLib.GroupTheory.CyclicTwo
public import CatLib.TensorCategory.Equivariantization.Strict

/-! # The tensor action exchanging two Deligne factors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory CategoricalGroupAction Functor.LaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

export CyclicTwo (Two)

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
local notation "Q" => Mat_ (LinearTensorProduct k C C)

def step (g : Two) : Q ⥤ Q := if g = 1 then 𝟭 _ else swap k C

theorem stepObj (g h : Two) (X : Q) :
    (step k C (g*h)).obj X = (step k C g).obj ((step k C h).obj X) := by
  rcases CyclicTwo.cases g with rfl | rfl <;> rcases CyclicTwo.cases h with rfl | rfl <;> rfl

theorem stepMap (g h : Two) {X Y : Q} (f : X ⟶ Y) :
    (step k C (g*h)).map f ≫ eqToHom (stepObj k C g h Y) =
      eqToHom (stepObj k C g h X) ≫ (step k C g).map ((step k C h).map f) := by
  rcases CyclicTwo.cases g with rfl | rfl <;> rcases CyclicTwo.cases h with rfl | rfl
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · exact (Category.comp_id ((swap k C).map f)).trans (Category.id_comp _).symm
  · exact (Category.comp_id ((swap k C).map f)).trans (Category.id_comp _).symm
  · change f ≫ 𝟙 _ = 𝟙 _ ≫ (swap k C).map ((swap k C).map f)
    rw [swap_twice,Category.comp_id,Category.id_comp]

@[instance_reducible] def action : CategoricalGroupAction Two Q :=
  ofStrict (step k C) rfl fun g h =>
    CategoryTheory.Functor.ext (stepObj k C g h) fun X Y f => by
      have e := stepMap k C g h f
      erw [← Category.assoc, ← e, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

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
    rcases CyclicTwo.cases g with rfl | rfl <;> rcases CyclicTwo.cases h with rfl | rfl
    · change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp
    · change (𝟙 _ ≫ ε (swap k C)) ≫ 𝟙 _ = ε (swap k C); simp
    · change (ε (swap k C) ≫ (swap k C).map (𝟙 _)) ≫ 𝟙 _ = ε (swap k C); simp
    · change (ε (swap k C) ≫ (swap k C).map (ε (swap k C))) ≫ 𝟙 _ = 𝟙 _
      simp [swap_unit]
  · intro X Y
    change (μ (step k C g) _ _ ≫ (step k C g).map (μ (step k C h) X Y)) ≫
      eqToHom (stepObj k C g h _).symm =
      (eqToHom (stepObj k C g h X).symm ⊗ₘ eqToHom (stepObj k C g h Y).symm) ≫ μ (step k C (g*h)) X Y
    rcases CyclicTwo.cases g with rfl | rfl <;> rcases CyclicTwo.cases h with rfl | rfl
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
