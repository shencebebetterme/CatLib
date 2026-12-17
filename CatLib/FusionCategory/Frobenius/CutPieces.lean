/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:43:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutExact

/-! # The common pieces of the two tensor filtrations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (c : TensorCut C) (X Y : C) (j : SimpleClass C)
    {K P B S M N : C} {i : K ⟶ P} {q : P ⟶ B} {u : S ⟶ M} {r : M ⟶ N}

local notation "m" => c.move (k := k) X Y j

def killed (q : P ⟶ B) (M : C) := LinearMap.ker (m q (𝟙 M))

def image (P : C) (u : S ⟶ M) := LinearMap.range (m (𝟙 P) u)

theorem meet [IsSplitMono u] (h : Complement i q) :
    LinearMap.range (m i u) =
      c.killed (k := k) X Y j q M ⊓ c.image (k := k) X Y j P u := by
  have eq (x : j.rep ⟶ (c.surround K S).F.obj (X ⊗ Y)) :
      m i u x = m (𝟙 P) u (m i (𝟙 S) x) := by
    simp only [move, Linear.rightComp_apply, Category.assoc, sides_comp, Category.id_comp,
      Category.comp_id]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [eq]
    refine ⟨LinearMap.mem_ker.mpr ?_, ⟨_,rfl⟩⟩
    have hx : m i (𝟙 S) x ∈ LinearMap.ker (m q (𝟙 S)) := by
      rw [← c.left_exact (k := k) X Y j S h]
      exact ⟨x,rfl⟩
    rw [← move_square, LinearMap.mem_ker.mp hx, map_zero]
  · rintro ⟨hy, x, rfl⟩
    have hx : m q (𝟙 S) x = 0 := by
      apply c.move_injective X Y j (𝟙 B) u
      rw [move_square, map_zero]
      exact hy
    obtain ⟨z, hz⟩ := (show x ∈ LinearMap.range (m i (𝟙 S)) from by
      rw [c.left_exact (k := k) X Y j S h]; exact hx)
    exact ⟨z, by rw [eq, hz]⟩

theorem image_quotient [IsSplitEpi r] (h : Complement i q) :
    LinearMap.range (m i (𝟙 N)) = (c.killed (k := k) X Y j q M).map (m (𝟙 P) r) := by
  rw [killed, ← c.left_exact (k := k) X Y j M h]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := c.move_surjective (k := k) X Y j (𝟙 K) r x
    exact ⟨_, ⟨z,rfl⟩, c.move_square X Y j i r z⟩
  · rintro ⟨_, ⟨x,rfl⟩, rfl⟩
    exact ⟨_, (c.move_square X Y j i r x).symm⟩

theorem splits {v : AbsoluteValue k ℝ} (hv : IsNonarchimedean v)
    (q : P ⟶ B) [IsSplitEpi q] (u : S ⟶ M)
    (b : Pair k (c.surround P M) X Y j)
    (h : (c.surround P M).Split X Y j v b) :
    SplitsSum v b.snd (c.killed (k := k) X Y j q M) (c.image (k := k) X Y j P u) := by
  let := c.left_epi X q
  have hl := c.sides_nat q (𝟙 M) X Y
  have hr := c.sides_nat (𝟙 P) u X Y
  erw [whiskerLeft_id, c.R.map_id, tensorHom_id] at hl
  erw [id_whiskerRight, c.L.map_id, id_tensorHom] at hr
  apply LeftSplit.splitsSum v hv b.snd _ _ ((c.surround P M).iso X Y) @h
    (c.L.map (q ▷ X)) (c.R.map (Y ◁ u))
  · intro z
    change z ≫ (c.sides q (𝟙 M)).app _ = 0 ↔ _
    erw [Category.assoc, ← hl, ← Category.assoc]
    exact ⟨fun hz => by rw [hz, zero_comp],
      fun hz => (cancel_mono ((c.surround B M).iso X Y).hom).mp (by rw [hz, zero_comp])⟩
  · intro z
    change (∃ y, y ≫ (c.sides (𝟙 P) u).app _ = z) ↔ _
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ ((c.surround P S).iso X Y).hom, ?_⟩
      erw [Category.assoc, ← hr, Category.assoc]
    · rintro ⟨y, hy⟩
      refine ⟨y ≫ ((c.surround P S).iso X Y).inv,
        (cancel_mono ((c.surround P M).iso X Y).hom).mp ?_⟩
      erw [Category.assoc, hr, Category.assoc, Iso.inv_hom_id_assoc, hy]

end CatLib.Frobenius.TensorCut
