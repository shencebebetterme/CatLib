/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:07:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockBounds

/-! # The normalized word norm

The non-Archimedean inequality of §6 follows by expanding the doubled
powers into individual tensor words. The number of summands is irrelevant.
Once the tensor equality is known, no further shuffling is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalPreadditive FusionCenter Limits
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    {A B D : C} {Word : C → Prop}

namespace BlockBounds
variable (t : BlockBounds Word)

theorem sum_le (hA : Word A) (hB : Word B) {ι : Type*} (I : Finset ι)
    (f : ι → (A ⟶ B)) (M : ℝ≥0) (hf : ∀ i, t.b (f i) ≤ M) :
    t.b (∑ i ∈ I, f i) ≤ M := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [t.zero hA hB]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (t.add_le hA hB _ _).trans (max_le (hf i) ih)

section Preadditive
variable [MonoidalPreadditive C]

/-- Expand a tensor power of a sum with a sharp bound on each summand. -/
theorem sum_expansion (hA : Word A) (hB : Word B) (f g : A ⟶ B) (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (z : I → (doubleWord A n ⟶ doubleWord B n)),
      doubleMap (f + g) n = ∑ i, z i ∧
      ∀ i, t.size (z i) ≤ max (t.size f) (t.size g) ^ (2 ^ n : ℕ) := by
  induction n with
  | zero =>
    refine ⟨Bool, inferInstance, fun i ↦ if i then f else g, ?_, ?_⟩
    · simp [doubleMap]
    · intro i
      cases i <;> simp
  | succ n ih =>
    obtain ⟨I, c, z, hz, hb⟩ := ih
    refine ⟨I × I, inferInstance, fun i ↦ z i.1 ⊗ₘ z i.2, ?_, ?_⟩
    · rw [doubleMap, hz]
      change (∑ i, z i) ⊗ₘ (∑ i, z i) = ∑ i : I × I, z i.1 ⊗ₘ z i.2
      rw [Fintype.sum_prod_type, sum_tensor]
      exact Finset.sum_congr rfl fun j _ ↦ tensor_sum _ _ _
    · rintro ⟨i,j⟩
      rw [pow_succ, pow_mul, pow_two, t.size_tensor (t.word hA n) (t.word hB n)
        (t.word hA n) (t.word hB n)]
      exact mul_le_mul' (hb i) (hb j)

theorem size_add (hA : Word A) (hB : Word B) (f g : A ⟶ B) :
    t.size (f + g) ≤ max (t.size f) (t.size g) := by
  apply le_of_dyadic_bound (t.K * t.K)
  intro n
  refine (t.size_pow_le _ n).trans ?_
  obtain ⟨I, c, z, hz, hb⟩ := t.sum_expansion hA hB f g n
  rw [hz, mul_assoc]
  refine mul_le_mul_right (t.sum_le (t.word hA n) (t.word hB n) _ z _ fun i ↦ ?_) _
  exact (t.compare (t.word hA n) (t.word hB n) (z i)).2.trans (mul_le_mul_right (hb i) _)

section Scalar
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]

theorem doubleMap_smul (a : k) (f : A ⟶ B) (n : ℕ) :
    doubleMap (a • f) n = a ^ (2 ^ n : ℕ) • doubleMap f n := by
  induction n with
  | zero => simp [doubleMap]
  | succ n ih =>
    rw [doubleMap, doubleMap, ih, pow_succ, pow_mul, pow_two]
    simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- The absolute value on the ground field is unchanged by normalization. -/
theorem size_smul (v : AbsoluteValue k ℝ≥0)
    (scalar : ∀ {U V}, Word U → Word V → ∀ (a : k) (f : U ⟶ V), t.b (a • f) = v a * t.b f)
    (hA : Word A) (hB : Word B) (a : k) (f : A ⟶ B) :
    t.size (a • f) = v a * t.size f := by
  have hs (n : ℕ) : t.b (doubleMap (a • f) n) =
      v a ^ (2 ^ n : ℕ) * t.b (doubleMap f n) := by
    rw [doubleMap_smul, scalar (t.word hA n) (t.word hB n), map_pow]
  apply le_antisymm <;> apply le_of_dyadic_bound (t.K * t.K) <;> intro n
  · refine (t.size_pow_le _ n).trans ?_
    rw [hs, mul_pow]
    refine (mul_le_mul_right (mul_le_mul_right (t.le_size_pow hA hB f n) (v a ^ (2 ^ n : ℕ))) t.K).trans_eq ?_
    ring
  · rw [mul_pow]
    calc
      _ ≤ v a ^ (2 ^ n : ℕ) * (t.K * t.b (doubleMap f n)) :=
        mul_le_mul_right (t.size_pow_le f n) _
      _ = t.K * t.b (doubleMap (a • f) n) := by rw [hs, mul_left_comm]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (t.le_size_pow hA hB _ _) _

end Scalar
end Preadditive

/-- For maps coming from upstairs it suffices to bound all tensor powers
by a single constant, which may depend on the map. -/
def BoundedPowers (f : A ⟶ B) : Prop := ∃ M, ∀ n, t.b (doubleMap f n) ≤ M

theorem BoundedPowers.size_le {t : BlockBounds Word} {f : A ⟶ B} (h : t.BoundedPowers f) :
    t.size f ≤ 1 := by
  obtain ⟨M, hM⟩ := h
  exact t.size_le_one f M hM

theorem size_id (hA : Word A) (h : ∀ {U}, Word U → t.b (𝟙 U) ≤ t.K) :
    t.size (𝟙 A) ≤ 1 := by
  apply t.size_le_one _ t.K
  intro n
  rw [doubleMap_id]
  exact h (t.word hA n)

variable [RightRigidCategory C]

/-- The word closure and structural estimates needed in Lemma 8.1.
The inequalities are on the coarse coordinates. -/
structure Structural (p : PivotalStructure C) : Prop where
  unit : Word (𝟙_ C)
  dual : ∀ {A}, Word A → Word (Aᘁ : C)
  id : ∀ {A}, Word A → t.b (𝟙 A) ≤ t.K
  assoc : ∀ {A B D}, Word A → Word B → Word D → t.BoundedPowers (α_ A B D).inv
  cap : ∀ {A}, Word A → t.BoundedPowers (pivotalCap p A)
  right : t.BoundedPowers (ρ_ (𝟙_ C)).hom
  rightInv : t.BoundedPowers (ρ_ (𝟙_ C)).inv

variable {p : PivotalStructure C}

/-- The fragment of Proposition 6.1 needed by the partial trace argument,
constructed from the uniform block estimates and structural maps. -/
def normalize [MonoidalPreadditive C] (u : t.Structural p) : WordNormBounds p Word where
  size := fun {_ _} f ↦ t.size f
  unit := u.unit
  tensor := t.tensor
  dual := u.dual
  pos := t.size_pos
  zero := t.size_zero
  add_le := t.size_add
  id_le := fun hA ↦ t.size_id hA u.id
  comp_le := t.size_comp
  tensor_eq := t.size_tensor
  assoc_inv_le := fun a b d ↦ (u.assoc a b d).size_le
  cap_le := fun a ↦ (u.cap a).size_le
  unitor := by
    intro A hA f
    have hh := t.tensor u.unit u.unit
    apply le_antisymm
    · exact (t.size_comp hA hh u.unit f _).trans (mul_le_of_le_one_right bot_le u.right.size_le)
    · have h := (t.size_comp hA u.unit hh (f ≫ (ρ_ (𝟙_ C)).hom) (ρ_ (𝟙_ C)).inv).trans
        (mul_le_of_le_one_right bot_le u.rightInv.size_le)
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h

variable [HasFiniteBiproducts C] [MonoidalPreadditive C]

theorem directSumBounds (u : t.Structural p)
    (sums : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → Word (⨁ U))
    (incl : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → ∀ j, t.BoundedPowers (biproduct.ι U j))
    (proj : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → ∀ j, t.BoundedPowers (biproduct.π U j)) :
    (t.normalize u).DirectSumBounds :=
  ⟨sums, fun U h j ↦ (incl U h j).size_le, fun U h j ↦ (proj U h j).size_le⟩

end BlockBounds
end CatLib.Frobenius
