/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:39:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairWidth
public import CatLib.FusionCategory.Frobenius.TensorCut

/-! # Descending the reference splitting in a varying tensor cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (c : TensorCut C) {A B D E : C} (X Y : C) (j : SimpleClass C)
    (v : AbsoluteValue k ℝ)

abbrev Pair (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (c : TensorCut C) (X Y : C) (j : SimpleClass C) :=
  BasisPair k (j.rep ⟶ c.F.obj (X ⊗ Y))

def Split (b : Pair k c X Y j) : Prop :=
  LeftSplit (c.L.obj X) (c.R.obj Y)
    (fun z : j.rep ⟶ _ => coordSupNorm v b.snd (z ≫ (c.iso X Y).inv))

def move (f : A ⟶ D) (g : B ⟶ E) :=
  Linear.rightComp k j.rep ((c.sides f g).app (X ⊗ Y))

theorem move_injective (f : A ⟶ D) (g : B ⟶ E) [IsSplitMono f] [IsSplitMono g] :
    Function.Injective (c.move (k := k) X Y j f g) := by
  let := c.sides_mono f g (X ⊗ Y)
  exact fun _ _ h => (cancel_mono _).mp h

theorem move_surjective (f : A ⟶ D) (g : B ⟶ E) [IsSplitEpi f] [IsSplitEpi g] :
    Function.Surjective (c.move (k := k) X Y j f g) := by
  let := c.sides_epi f g (X ⊗ Y)
  intro x
  exact ⟨x ≫ section_ ((c.sides f g).app (X ⊗ Y)), by simp [move]⟩

theorem sides_inv (f : A ⟶ D) (g : B ⟶ E) :
    (c.L.map (f ▷ X) ⊗ₘ c.R.map (Y ◁ g)) ≫ ((c.surround D E).iso X Y).inv =
      ((c.surround A B).iso X Y).inv ≫ (c.sides f g).app (X ⊗ Y) := by
  rw [← cancel_mono ((c.surround D E).iso X Y).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, sides_nat, Iso.inv_hom_id_assoc]

theorem left_mono (f : A ⟶ D) [IsSplitMono f] : IsSplitMono (c.L.map (f ▷ X)) := by
  refine IsSplitMono.mk' ⟨c.L.map (retraction f ▷ X), ?_⟩
  rw [← c.L.map_comp, ← comp_whiskerRight, IsSplitMono.id, id_whiskerRight, c.L.map_id]

theorem left_epi (f : A ⟶ D) [IsSplitEpi f] : IsSplitEpi (c.L.map (f ▷ X)) := by
  refine IsSplitEpi.mk' ⟨c.L.map (section_ f ▷ X), ?_⟩
  rw [← c.L.map_comp, ← comp_whiskerRight, IsSplitEpi.id, id_whiskerRight, c.L.map_id]

variable {c X Y j v} {f : A ⟶ D} {g : B ⟶ E}
    {a : Pair k (c.surround A B) X Y j} {b : Pair k (c.surround D E) X Y j}

theorem Split.restrict [IsSplitMono f] (h : (c.surround D E).Split X Y j v b)
    (hi : b.Restricts v a (c.move (k := k) X Y j f g)) :
    (c.surround A B).Split X Y j v a := by
  let := c.left_mono X f
  unfold Split at h ⊢
  apply LeftSplit.induced (u := c.L.map (f ▷ X)) (v := c.R.map (Y ◁ g))
    (a := 𝟙 _) (b := 𝟙 _) @h
  constructor
  · intro z
    dsimp only
    rw [id_tensorHom_id, Category.comp_id, Category.assoc, sides_inv,
      ← Category.assoc, hi.2]
    exact le_rfl
  · intro z
    refine ⟨z, by rw [id_tensorHom_id, Category.comp_id], ?_⟩
    dsimp only
    rw [Category.assoc, sides_inv, ← Category.assoc, hi.2]
    exact le_rfl

theorem Split.project [IsSplitEpi f] (h : (c.surround A B).Split X Y j v a)
    (hp : a.Projects v b (c.move (k := k) X Y j f g)) :
    (c.surround D E).Split X Y j v b := by
  let := c.left_epi X f
  unfold Split at h ⊢
  apply LeftSplit.induced (u := 𝟙 _) (v := 𝟙 _) (a := c.L.map (f ▷ X))
    (b := c.R.map (Y ◁ g)) @h
  constructor
  · intro z
    dsimp only
    rw [id_tensorHom_id, Category.comp_id, Category.assoc, sides_inv, ← Category.assoc]
    exact hp.2.1 _
  · intro z
    obtain ⟨y, hy, hz⟩ := hp.2.2 (z ≫ ((c.surround D E).iso X Y).inv)
    refine ⟨y ≫ ((c.surround A B).iso X Y).hom, ?_, ?_⟩
    · rw [Category.assoc, ← sides_nat, ← Category.assoc]
      change c.move (k := k) X Y j f g y ≫ _ = _
      rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · dsimp only
      rw [id_tensorHom_id, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact hz

end CatLib.Frobenius.TensorCut
