/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:38:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PartialTrace
public import Mathlib.Basic.NNReal.Basic

/-! # From approximate lifts to partial trace bounds

Lemmas 8.1–8.2 of Hexagon 2612.01644v2, in multiplicative notation.
The estimates of Proposition 6.1 are required only on words. The closed
object `B` may be a retract of a word without being a word itself.
The cyclic shift construction, nearly optimal lifts, and a uniform bound
on the iterated actions remain inputs to these implications.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
open scoped NNReal

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {X B W : C}

/-- The right-associated word with `m` copies of `X` followed by `W`. -/
def actionWord (X W : C) : ℕ → C
  | 0 => W
  | n + 1 => X ⊗ actionWord X W n

/-- Start at the right by applying `π : W ⟶ B`, then act `m` times by `L`. -/
def iteratedAction (L : X ⊗ B ⟶ B) (π : W ⟶ B) : ∀ m, actionWord X W m ⟶ B
  | 0 => π
  | n + 1 => X ◁ iteratedAction L π n ≫ L

variable [Preadditive C]

/-- The fragment of (6.1) used to estimate the sliding identity. The value
of `size` outside word-to-word morphisms is immaterial. The tensor equality
permits cancellation of the auxiliary scalar-valued morphism. -/
structure WordNormBounds (p : PivotalStructure C) (Word : C → Prop) where
  size : ∀ ⦃A B : C⦄, (A ⟶ B) → ℝ≥0
  unit : Word (𝟙_ C)
  tensor : ∀ {A B}, Word A → Word B → Word (A ⊗ B)
  dual : ∀ {A}, Word A → Word (Aᘁ : C)
  pos : ∀ {A B}, Word A → Word B → ∀ (f : A ⟶ B), f ≠ 0 → 0 < size f
  zero : ∀ {A B}, Word A → Word B → size (0 : A ⟶ B) = 0
  add_le : ∀ {A B}, Word A → Word B → ∀ (f g : A ⟶ B), size (f + g) ≤ max (size f) (size g)
  id_le : ∀ {A}, Word A → size (𝟙 A) ≤ 1
  comp_le : ∀ {A B D}, Word A → Word B → Word D → ∀ (f : A ⟶ B) (g : B ⟶ D),
    size (f ≫ g) ≤ size f * size g
  tensor_eq : ∀ {A B D E}, Word A → Word B → Word D → Word E →
    ∀ (f : A ⟶ B) (g : D ⟶ E), size (f ⊗ₘ g) = size f * size g
  assoc_inv_le : ∀ {A B D}, Word A → Word B → Word D → size (α_ A B D).inv ≤ 1
  cap_le : ∀ {A}, Word A → size (pivotalCap p A) ≤ 1
  unitor : ∀ {A}, Word A → ∀ (f : A ⟶ (𝟙_ C) ⊗ (𝟙_ C)),
    size (f ≫ (ρ_ (𝟙_ C)).hom) = size f

namespace WordNormBounds
variable {p : PivotalStructure C} {Word : C → Prop} (s : WordNormBounds p Word)

/-- Only composition, tensoring and structural maps between words enter
the bound for a closure with an arbitrary input `t`. -/
theorem closure_le {P Y : C} (hX : Word X) (hP : Word P) (hY : Word Y)
    (M : X ⊗ P ⟶ P) (t : Y ⟶ P ⊗ (Pᘁ : C)) :
    s.size (actionClosure p M t) ≤ s.size M * s.size t := by
  have hd := s.dual hP
  have hpd := s.tensor hP hd
  have ht : s.size (X ◁ t) ≤ s.size t := by
    rw [← id_tensorHom, s.tensor_eq hX hX hY hpd]
    exact mul_le_of_le_one_left (by simp) (s.id_le hX)
  have hm : s.size (M ▷ (Pᘁ : C)) ≤ s.size M := by
    rw [← tensorHom_id, s.tensor_eq (s.tensor hX hP) hP hd hd]
    exact mul_le_of_le_one_right (by simp) (s.id_le hd)
  have h₁ := s.comp_le (s.tensor (s.tensor hX hP) hd) hpd s.unit
    (M ▷ (Pᘁ : C)) (pivotalCap p P)
  have h₂ := s.comp_le (s.tensor hX hpd) (s.tensor (s.tensor hX hP) hd) s.unit
    (α_ X P (Pᘁ : C)).inv (M ▷ (Pᘁ : C) ≫ pivotalCap p P)
  rw [mul_comm]
  refine (s.comp_le (s.tensor hX hY) (s.tensor hX hpd) s.unit (X ◁ t) _).trans
    (mul_le_mul' ht (h₂.trans ?_))
  exact (mul_le_of_le_one_left (by simp) (s.assoc_inv_le hX hP hd)).trans
    (h₁.trans ((mul_le_of_le_one_right (by simp) (s.cap_le hP)).trans hm))

/-- The scalar-lift input of Lemma 7.1 specialized to the pullback of the
cup along the epimorphism `q`. The word `Y` may depend on the allowed loss. -/
def HasScalarLifts (B : C) : Prop :=
  ∀ {P : C}, Word P → ∀ (q : P ⟶ B), Epi q → ∀ ε : ℝ≥0, 1 < ε →
    ∃ (Y : C), Word Y ∧ ∃ (t₀ : Y ⟶ P ⊗ (Bᘁ : C)) (a : Y ⟶ 𝟙_ C),
      a ≠ 0 ∧ t₀ ≫ q ▷ (Bᘁ : C) = a ≫ η_ B (Bᘁ) ∧
      s.size (t₀ ≫ P ◁ qᘁ) < ε * s.size a

/-- Letting the loss tend to one removes the auxiliary input in Lemma 8.1. -/
theorem trace_le_of_lifts (hX : Word X) (hl : s.HasScalarLifts B)
    (L : X ⊗ B ⟶ B) {P : C} (hP : Word P) (M : X ⊗ P ⟶ P)
    (q : P ⟶ B) (hq : Epi q) (hM : M ≫ q = X ◁ q ≫ L) :
    s.size (actionPartialTrace p L) ≤ s.size M := by
  have estimate (ε : ℝ≥0) (hε : 1 < ε) :
      s.size (actionPartialTrace p L) ≤ s.size M * ε := by
    obtain ⟨Y, hY, t₀, a, ha, ht, hs⟩ := hl hP q hq ε hε
    have h := s.closure_le hX hP hY M (t₀ ≫ P ◁ qᘁ)
    rw [actionPartialTrace_slide p L M q t₀ a hM ht, s.unitor (s.tensor hX hY),
      s.tensor_eq hX s.unit hY s.unit] at h
    apply le_of_mul_le_mul_right _ (s.pos hY s.unit a ha)
    rw [mul_assoc]
    exact h.trans (mul_le_mul_right hs.le _)
  by_cases hm : s.size M = 0
  · simpa [hm] using estimate 2 one_lt_two
  by_contra! h
  obtain ⟨ε, hε, h'⟩ := exists_between ((one_lt_div (pos_of_ne_zero hm)).mpr h)
  exact (estimate ε hε).not_gt (by rw [mul_comm]; exact (lt_div_iff₀ (pos_of_ne_zero hm)).mp h')

/-- The cyclic shift input of Lemma 8.1. There must be an intertwining
epimorphism for every strict upper bound on the size of the iterated
action. This includes the case where the iterated action vanishes. -/
def HasControlledShifts (L : X ⊗ B ⟶ B) (π : W ⟶ B) (i : B ⟶ W) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ R : ℝ≥0, s.size (iteratedAction L π m ≫ i) < R →
    ∃ P : C, Word P ∧ ∃ (M : X ⊗ P ⟶ P) (q : P ⟶ B),
      Epi q ∧ M ≫ q = X ◁ q ≫ L ∧ s.size M ^ m ≤ R

/-- Lemma 8.1 in multiplicative notation, given the shift and lift data.
Taking the infimum over all strict bounds avoids any nonvanishing
requirement on the iterated action. -/
theorem trace_pow_le (hX : Word X) (hl : s.HasScalarLifts B)
    {L : X ⊗ B ⟶ B} {π : W ⟶ B} {i : B ⟶ W} (hs : s.HasControlledShifts L π i)
    (m : ℕ) (hm : 0 < m) :
    s.size (actionPartialTrace p L) ^ m ≤ s.size (iteratedAction L π m ≫ i) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro R hR
  obtain ⟨P, hP, M, q, hq, hM, hb⟩ := hs m hm R hR
  exact (pow_le_pow_left₀ (by simp) (s.trace_le_of_lifts hX hl L hP M q hq hM) m).trans hb

/-- The limiting implication of Lemma 8.2. Any bound on all positive
iterates forces the partial trace into the unit ball. -/
theorem trace_le_one (hX : Word X) (hl : s.HasScalarLifts B)
    {L : X ⊗ B ⟶ B} {π : W ⟶ B} {i : B ⟶ W} (hs : s.HasControlledShifts L π i)
    (D : ℝ≥0) (hd : ∀ m : ℕ, 0 < m → s.size (iteratedAction L π m ≫ i) ≤ D) :
    s.size (actionPartialTrace p L) ≤ 1 := by
  by_contra! h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt D h
  have hsucc := pow_le_pow_right₀ h.le (Nat.le_succ m)
  exact hm.not_ge (hsucc.trans ((s.trace_pow_le hX hl hs _ (Nat.succ_pos m)).trans
    (hd _ (Nat.succ_pos m))))

/-- The ultrametric inequality does not introduce a factor counting the
number of summands. -/
theorem sum_le {A D : C} (hA : Word A) (hD : Word D)
    {ι : Type*} (I : Finset ι) (f : ι → (A ⟶ D))
    (R : ℝ≥0) (hf : ∀ i, s.size (f i) ≤ R) : s.size (∑ i ∈ I, f i) ≤ R := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [s.zero hA hD]
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj]
    exact (s.add_le hA hD _ _).trans (max_le (hf j) ih)

/-- The finite-list argument of Lemma 8.2. Each iterated action factors
as a sum through a fixed finite list of arrows `F j` with uniformly bounded
input maps. The number of terms is allowed to grow with `m`. -/
theorem trace_le_one_of_expansion (hX : Word X) (hW : Word W) (hl : s.HasScalarLifts B)
    {L : X ⊗ B ⟶ B} {π : W ⟶ B} {i : B ⟶ W} (hs : s.HasControlledShifts L π i)
    {ι : Type*} [Fintype ι] (Z : ι → C) (hZ : ∀ j, Word (Z j)) (F : ∀ j, Z j ⟶ W)
    (D : ℝ≥0) (hd : ∀ m : ℕ, 0 < m → ∃ (r : ℕ) (j : Fin r → ι)
      (g : ∀ a, actionWord X W m ⟶ Z (j a)),
      (∀ a, s.size (g a) ≤ D) ∧ iteratedAction L π m ≫ i = ∑ a, g a ≫ F (j a)) :
    s.size (actionPartialTrace p L) ≤ 1 := by
  apply s.trace_le_one hX hl hs (D * ∑ j, s.size (F j))
  intro m hm
  have word (n : ℕ) : Word (actionWord X W n) := by
    induction n with
    | zero => exact hW
    | succ _ ih => exact s.tensor hX ih
  obtain ⟨r, j, g, hg, eq⟩ := hd m hm
  rw [eq]
  refine s.sum_le (word m) hW _ _ _ fun a ↦ ?_
  refine (s.comp_le (word m) (hZ (j a)) hW (g a) (F (j a))).trans (mul_le_mul' (hg a) ?_)
  exact Finset.single_le_sum (f := fun b ↦ s.size (F b)) (fun _ _ ↦ by simp)
    (Finset.mem_univ (j a))

end WordNormBounds
end CatLib.Frobenius
