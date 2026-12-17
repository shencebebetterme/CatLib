/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:15:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutNorm

/-! # Left projections on subquotients of a fixed cut

A subobject of the left quotient pulls back to a subobject of the
original left word. A projection onto this preimage fixes the kernel
of the quotient, so it descends. On the right the projection acts by
the identity throughout. It stays contractive for each attained
subquotient norm, regardless of the filtration length.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [Abelian C] {S U L H : C}

private theorem descend_retraction (a : S ⟶ L) [IsSplitEpi a] (i : H ⟶ L) [Mono i]
    (r : S ⟶ pullback a i) (hr : pullback.fst a i ≫ r = 𝟙 _) :
    ∃ s : L ⟶ H, i ≫ s = 𝟙 H ∧ a ≫ s = r ≫ pullback.snd a i := by
  have he {X : C} (x : X ⟶ S) (y : X ⟶ H) (h : x ≫ a = y ≫ i) :
      x ≫ r ≫ pullback.snd a i = y := by
    let t := pullback.lift x y h
    have ht : x ≫ r = t := by
      calc
        _ = (t ≫ pullback.fst a i) ≫ r := by rw [pullback.lift_fst]
        _ = _ := by rw [Category.assoc, hr, Category.comp_id]
    rw [← Category.assoc, ht, pullback.lift_snd]
  let b := section_ a
  have hb : b ≫ a = 𝟙 _ := IsSplitEpi.id a
  refine ⟨b ≫ r ≫ pullback.snd a i, ?_, ?_⟩
  · rw [← Category.assoc]
    exact he _ (𝟙 H) (by rw [Category.assoc, hb, Category.comp_id, Category.id_comp])
  · have h := he (𝟙 S - a ≫ b) 0 (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb, Category.comp_id,
        sub_self, zero_comp])
    rw [Preadditive.sub_comp, sub_eq_zero, Category.id_comp, Category.assoc] at h
    exact h.symm

variable [MonoidalCategory C] {V T R Y : C}

/-- Every left subobject has a contractive projection after tensoring
by the identity on the right. -/
def LeftSplit (U V : C) (n : (Y ⟶ U ⊗ V) → ℝ≥0) : Prop :=
  ∀ {H : C} (i : H ⟶ U) [Mono i], ∃ r : U ⟶ H, i ≫ r = 𝟙 H ∧
    ∀ x, n (x ≫ (r ≫ i) ▷ V) ≤ n x

omit [Abelian C] in
def CutInduced (u : S ⟶ U) (v : T ⟶ V) (a : S ⟶ L) (b : T ⟶ R)
    (n : (Y ⟶ U ⊗ V) → ℝ≥0) (m : (Y ⟶ L ⊗ R) → ℝ≥0) : Prop :=
  (∀ z, m (z ≫ (a ⊗ₘ b)) ≤ n (z ≫ (u ⊗ₘ v))) ∧
    ∀ x, ∃ z, z ≫ (a ⊗ₘ b) = x ∧ n (z ≫ (u ⊗ₘ v)) ≤ m x

theorem LeftSplit.induced {u : S ⟶ U} [Mono u] {v : T ⟶ V}
    {a : S ⟶ L} [IsSplitEpi a] {b : T ⟶ R}
    {n : (Y ⟶ U ⊗ V) → ℝ≥0} {m : (Y ⟶ L ⊗ R) → ℝ≥0}
    (hn : LeftSplit U V n) (hm : CutInduced u v a b n m) : LeftSplit L R m := by
  intro H i hi
  obtain ⟨r, hr, hle⟩ := hn (pullback.fst a i ≫ u)
  obtain ⟨s, hs, he⟩ := descend_retraction a i (u ≫ r) (by rw [← Category.assoc]; exact hr)
  let p := (u ≫ r) ≫ pullback.fst a i
  have hp : p ≫ a = a ≫ s ≫ i := by
    rw [← Category.assoc a, he]
    simp only [p, Category.assoc, pullback.condition]
  have hp' : p ≫ u = u ≫ r ≫ pullback.fst a i ≫ u := by simp [p]
  refine ⟨s, hs, fun x => ?_⟩
  obtain ⟨z, rfl, hz⟩ := hm.2 x
  have h := hm.1 (z ≫ p ▷ T)
  rw [Category.assoc, Category.assoc, whiskerRight_comp_tensorHom,
    whiskerRight_comp_tensorHom, hp, hp'] at h
  rw [Category.assoc, tensorHom_comp_whiskerRight]
  apply h.trans
  have hh := hle (z ≫ (u ⊗ₘ v))
  rw [Category.assoc, tensorHom_comp_whiskerRight] at hh
  exact hh.trans hz

end CatLib.Frobenius
