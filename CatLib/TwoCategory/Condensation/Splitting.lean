/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:01:22 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Separable

/-! # Splitting a unital 2-condensation monad

A 2-condensation makes whiskering with its two legs faithful on the
appropriate Hom-categories. Consequently the two unit laws for the
induced multiplication imply the triangle identities. This turns any
splitting of a 2-condensation monad carrying a unit into a separable
splitting of that monad, with the same target and comparison.

Compare the definitions in Douglas–Reutter, *Fusion 2-categories and
a state-sum invariant for 4-manifolds*, §1.3, and Décoppet, *The Morita
Theory of Fusion 2-Categories*, §1.2.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {X Y Z : B} {e : X ⟶ X}

namespace Condensation
variable (c : Condensation X Y)

/-- A 2-cell `α : p ⟶ q` with codomain object `Y` is recovered by inserting
the retract of `𝟙 Y` around `α ▷ c.g`. -/
theorem recover_whiskerRight {p q : Z ⟶ Y} (α : p ⟶ q) :
    𝟙 p ⊗≫ p ◁ c.retraction.i ⊗≫ (α ▷ c.g) ▷ c.f ⊗≫ q ◁ c.retraction.r ⊗≫ 𝟙 q = α := by
  calc
    _ = 𝟙 p ⊗≫ p ◁ c.retraction.i ⊗≫
        (α ▷ (c.g ≫ c.f) ≫ q ◁ c.retraction.r) ⊗≫ 𝟙 q := by bicategory
    _ = 𝟙 p ⊗≫ p ◁ (c.retraction.i ≫ c.retraction.r) ⊗≫ α := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by rw [c.retraction.retract]; bicategory

/-- Right whiskering by the return leg reflects equality of 2-cells. -/
theorem whiskerRight_injective {p q : Z ⟶ Y} :
    Function.Injective (fun α : p ⟶ q => α ▷ c.g) := by
  intro α β h
  change α ▷ c.g = β ▷ c.g at h
  exact (c.recover_whiskerRight α).symm.trans (by rw [h, c.recover_whiskerRight])

/-- A 2-cell `α : p ⟶ q` with domain object `Y` is recovered by inserting
the retract of `𝟙 Y` around `c.f ◁ α`. -/
theorem recover_whiskerLeft {p q : Y ⟶ Z} (α : p ⟶ q) :
    𝟙 p ⊗≫ c.retraction.i ▷ p ⊗≫ c.g ◁ c.f ◁ α ⊗≫ c.retraction.r ▷ q ⊗≫ 𝟙 q = α := by
  calc
    _ = 𝟙 p ⊗≫ c.retraction.i ▷ p ⊗≫
        ((c.g ≫ c.f) ◁ α ≫ c.retraction.r ▷ q) ⊗≫ 𝟙 q := by bicategory
    _ = 𝟙 p ⊗≫ (c.retraction.i ≫ c.retraction.r) ▷ p ⊗≫ α := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by rw [c.retraction.retract]; bicategory

/-- Left whiskering by the forward leg reflects equality of 2-cells. -/
theorem whiskerLeft_injective {p q : Y ⟶ Z} :
    Function.Injective (fun α : p ⟶ q => c.f ◁ α) := by
  intro α β h
  change c.f ◁ α = c.f ◁ β at h
  exact (c.recover_whiskerLeft α).symm.trans (by rw [h, c.recover_whiskerLeft])

/-- A unit for the induced multiplication makes the two legs adjoint
with counit `c.retraction.r` and section `c.retraction.i`. -/
def adjunctionOfUnit (η : 𝟙 X ⟶ c.f ≫ c.g)
    (left : η ▷ (c.f ≫ c.g) ≫ c.mul = (λ_ (c.f ≫ c.g)).hom)
    (right : (c.f ≫ c.g) ◁ η ≫ c.mul = (ρ_ (c.f ≫ c.g)).hom) :
    SeparableAdjunction c.f c.g where
  unit := η
  counit := c.retraction.r
  left_triangle := by
    apply c.whiskerRight_injective
    calc
      _ = 𝟙 _ ⊗≫ (η ▷ (c.f ≫ c.g) ≫ c.mul) ⊗≫ 𝟙 _ := by
        unfold leftZigzag mul
        bicategory
      _ = _ := by rw [left]; bicategory
  right_triangle := by
    apply c.whiskerLeft_injective
    calc
      _ = 𝟙 _ ⊗≫ ((c.f ≫ c.g) ◁ η ≫ c.mul) ⊗≫ 𝟙 _ := by
        unfold rightZigzag mul
        bicategory
      _ = _ := by rw [right]; bicategory
  section_ := c.retraction.i
  section_counit := c.retraction.retract

end Condensation

namespace SeparableMonad
variable (m : SeparableMonad e) (s : m.toCondensationMonad.Splitting)

local notation "T" => s.condensation.f ≫ s.condensation.g

/-- The transported unit `η ≫ θ⁻¹` is a left unit for the contraction
on the return composite `f ≫ g`. -/
theorem splitting_one_mul :
    (m.monad.one ≫ s.iso.inv) ▷ (T) ≫ s.condensation.mul = (λ_ (T)).hom := by
  apply (cancel_mono s.iso.hom).mp
  have unit : m.monad.one ▷ e ≫ m.toCondensationMonad.mul = (λ_ e).hom := m.monad.one_mul
  rw [Category.assoc, s.mul, ← Category.assoc, ← comp_whiskerRight, Category.assoc,
    s.iso.inv_hom_id, Category.comp_id, ← whisker_exchange_assoc, unit]
  exact leftUnitor_naturality s.iso.hom

/-- The transported unit `η ≫ θ⁻¹` is also a right unit for the contraction. -/
theorem splitting_mul_one :
    (T) ◁ (m.monad.one ≫ s.iso.inv) ≫ s.condensation.mul = (ρ_ (T)).hom := by
  apply (cancel_mono s.iso.hom).mp
  have unit : e ◁ m.monad.one ≫ m.toCondensationMonad.mul = (ρ_ e).hom := m.monad.mul_one
  rw [Category.assoc, s.mul, whisker_exchange_assoc, ← Category.assoc (e ◁ _),
    ← whiskerLeft_comp, Category.assoc, s.iso.inv_hom_id, Category.comp_id, unit]
  exact rightUnitor_naturality s.iso.hom

/-- A splitting of the underlying 2-condensation monad gives a separable
splitting with the same target, legs and comparison `θ : f ≫ g ≅ e`. -/
def separableSplitting : SeparableSplitting m.monad where
  target := s.target
  f := s.condensation.f
  g := s.condensation.g
  adj := s.condensation.adjunctionOfUnit (m.monad.one ≫ s.iso.inv)
    (m.splitting_one_mul s) (m.splitting_mul_one s)
  iso := s.iso
  unit := by
    change (m.monad.one ≫ s.iso.inv) ≫ s.iso.hom = m.monad.one
    rw [Category.assoc, s.iso.inv_hom_id, Category.comp_id]
  mul := s.mul

end SeparableMonad

/-- In a bicategory splitting all 2-condensation monads, a monad is
separable iff it admits a separable splitting in the sense of Douglas–Reutter. -/
theorem IsCondensationComplete.separable_iff_splits (h : IsCondensationComplete B)
    (e : X ⟶ X) [m : MonObj e] :
    IsSeparableAlgebraObject e ↔ Nonempty (SeparableSplitting m) := by
  constructor
  · rintro ⟨d, lin, sp⟩
    let t := SeparableMonad.mk m d lin sp
    obtain ⟨s⟩ := h t.toCondensationMonad
    exact ⟨t.separableSplitting s⟩
  · rintro ⟨s⟩
    exact s.isSeparable

end CatLib.TwoCategory
