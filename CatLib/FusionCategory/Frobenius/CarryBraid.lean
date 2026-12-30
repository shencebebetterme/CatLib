/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:34:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidPlacement

/-! # Transporting placements by a braid on a word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : C}

variable {P : Slots T} {m n : ℕ} {A B D E : Word C} [BraidedCategory C]

theorem Place.prefix {f} (h : Place P m A n f) (b : GroupOn m) :
    ∃ c : GroupOn n, move T b ▷ A.obj ≫ f = f ≫ move T c := by
  induction h with
  | nil => exact ⟨b,rightUnitor_naturality _⟩
  | atom m X hi =>
    refine ⟨addStrand _ b,?_⟩
    rw [move_addStrand]
    rw [whisker_exchange]
  | @pair m k n A B f g _ _ ha hb =>
    obtain ⟨b',eb⟩ := ha b
    obtain ⟨c,ec⟩ := hb b'
    refine ⟨c,?_⟩
    change move T b ▷ (A.obj ⊗ B.obj) ≫ _ ≫ _ ≫ _ = _
    rw [whiskerRight_tensor,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      ← Category.assoc ((move T b ▷ A.obj) ▷ B.obj),← comp_whiskerRight,eb,
      comp_whiskerRight,Category.assoc,ec,Category.assoc,Category.assoc]

def Carries (P : Slots T) (A B : Word C) (f : A.obj ⟶ B.obj) : Prop :=
  ∀ {m n : ℕ} {j}, Place P m B n j → ∃ i, Place P m A n i ∧
    ∃ b : GroupOn n, word T m ◁ f ≫ j = i ≫ move T b

namespace Carries

theorem identity (P : Slots T) (A : Word C) : Carries P A A (𝟙 _) :=
  fun {_ _ j} hj => ⟨j,hj,1,by simp [move]⟩

theorem comp {f g} (h : Carries P A B f) (l : Carries P B D g) :
    Carries P A D (f ≫ g) := by
  intro m n j hj
  obtain ⟨i,hi,b,hb⟩ := l hj
  obtain ⟨k,hk,c,hc⟩ := h hi
  refine ⟨k,hk,b*c,?_⟩
  rw [whiskerLeft_comp,Category.assoc,hb,← Category.assoc,hc]
  simp only [move,map_mul,Aut.mul_asIso,Iso.trans_hom,Category.assoc]

theorem tensor {f g} (h : Carries P A B f) (l : Carries P D E g) :
    Carries P (.pair A D) (.pair B E) (f ⊗ₘ g) := by
  intro m n j hj
  cases hj with
  | @pair _ k _ _ _ a d ha hd =>
    obtain ⟨i,hi,b,hb⟩ := h ha
    obtain ⟨u,hu,c,hc⟩ := l hd
    obtain ⟨z,hz⟩ := hu.prefix b
    refine ⟨_,hi.pair hu,c*z,?_⟩
    have eh : word T m ◁ (f ⊗ₘ g) ≫ (α_ _ _ _).inv =
        (α_ _ _ _).inv ≫ ((word T m ◁ f) ▷ D.obj) ≫ (word T m ⊗ B.obj) ◁ g := by
      rw [← id_tensorHom,associator_inv_naturality,id_tensorHom,MonoidalCategory.tensorHom_def]
    rw [reassoc_of% eh,whisker_exchange_assoc a,← Category.assoc ((word T m ◁ f) ▷ D.obj),
      ← comp_whiskerRight,hb,comp_whiskerRight,Category.assoc,hc,
      ← Category.assoc (move T b ▷ D.obj),hz]
    simp only [move,map_mul,Aut.mul_asIso,Iso.trans_hom,Category.assoc]

end Carries

end CatLib.Frobenius.Alexander
