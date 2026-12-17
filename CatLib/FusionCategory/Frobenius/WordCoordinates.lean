/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:13:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordMoves
public import CatLib.FusionCategory.Frobenius.WordNormalization
public import CatLib.FusionCategory.Frobenius.DeligneTrace

/-! # From the block coordinate estimates to the normalized tensor norm

In §6 of Hexagon 2612.01644v2 the coordinate norm has bounded distortion
under the operations of the category. This file derives the reverse tensor
estimate from the pivotal trace pairing and the uniform regrouping bound
from the actual half-braidings. All input estimates refer to individual
operations or to the images of integral maps upstairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
open scoped NNReal MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A B D E : C} {Word : C → Prop}

/-- The coordinate estimates (6.2). The last field is the lower bound
on the dual norm, witnessed by one test map. In orthogonal coordinates
one may test a single maximizing coordinate on the opposite block. -/
structure WordCoordinates (s : WordMoves Word) (p : PivotalStructure C)
    (v : AbsoluteValue k ℝ≥0) where
  b : ∀ ⦃A B : C⦄, (A ⟶ B) → ℝ≥0
  K : ℝ≥0
  one_le : 1 ≤ K
  pos : ∀ {A B}, Word A → Word B → ∀ (f : A ⟶ B), f ≠ 0 → 0 < b f
  zero : ∀ {A B}, Word A → Word B → b (0 : A ⟶ B) = 0
  add_le : ∀ {A B}, Word A → Word B → ∀ (f g : A ⟶ B), b (f + g) ≤ max (b f) (b g)
  scalar : ∀ {A B}, Word A → Word B → ∀ (a : k) (f : A ⟶ B), b (a • f) = v a * b f
  good_le : ∀ {A B} {f : A ⟶ B}, s.good f → b f ≤ K
  cup : ∀ {A}, Word A → s.good (η_ A (Aᘁ))
  eval : ∀ {A}, Word A → s.good (ε_ A (Aᘁ))
  leftInv : ∀ {A}, Word A → s.good (λ_ A).inv
  right : ∀ {A}, Word A → s.good (ρ_ A).hom
  rightInv : ∀ {A}, Word A → s.good (ρ_ A).inv
  cap : ∀ {A}, Word A → s.good (pivotalCap p A)
  comp_le : ∀ {A B D}, Word A → Word B → Word D → ∀ (f : A ⟶ B) (g : B ⟶ D),
    b (f ≫ g) ≤ K * (b f * b g)
  tensor_le : ∀ {A B D E}, Word A → Word B → Word D → Word E →
    ∀ (f : A ⟶ B) (g : D ⟶ E), b (f ⊗ₘ g) ≤ K * (b f * b g)
  trace_le : ∀ {A B}, Word A → Word B → ∀ (f : A ⟶ B) (g : B ⟶ A),
    v (comparisonTrace k p.iso A (f ≫ g)) ≤ K * (b f * b g)
  test : ∀ {A B}, Word A → Word B → ∀ (f : A ⟶ B), f ≠ 0 →
    ∃ g : B ⟶ A, 0 < b g ∧ b f * b g ≤ K * v (comparisonTrace k p.iso A (f ≫ g))

namespace WordCoordinates
variable {s : WordMoves Word} {p : PivotalStructure C} {v : AbsoluteValue k ℝ≥0}
    (t : WordCoordinates s p v)

/-- A tensor cannot shrink too far in the block coordinates. Apply
opposite test maps separately, then close the tensor product. -/
theorem le_tensor (ha : Word A) (hb : Word B) (hd : Word D) (he : Word E)
    (f : A ⟶ B) (g : D ⟶ E) :
    t.b f * t.b g ≤ t.K ^ 4 * t.b (f ⊗ₘ g) := by
  by_cases hf : f = 0
  · simp [hf, t.zero ha hb]
  by_cases hg : g = 0
  · simp [hg, t.zero hd he]
  obtain ⟨x, hx, fx⟩ := t.test ha hb f hf
  obtain ⟨y, hy, gy⟩ := t.test hd he g hg
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  have ht := t.trace_le (s.tensor ha hd) (s.tensor hb he) (f ⊗ₘ g) (x ⊗ₘ y)
  rw [tensorHom_comp_tensorHom, comparisonTrace_tensor, map_mul] at ht
  calc
    _ = (t.b f * t.b x) * (t.b g * t.b y) := mul_mul_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul' fx gy
    _ = t.K ^ 2 * (v (comparisonTrace k p.iso A (f ≫ x)) *
        v (comparisonTrace k p.iso D (g ≫ y))) := by ring
    _ ≤ t.K ^ 2 * (t.K * (t.b (f ⊗ₘ g) * (t.K * (t.b x * t.b y)))) :=
      mul_le_mul_right (ht.trans (mul_le_mul_right
        (mul_le_mul_right (t.tensor_le hb ha he hd x y) _) _)) _
    _ = _ := by ring

theorem bent_le (ha : Word A) (hb : Word B) (f : A ⟶ B) :
    t.b (bent f) ≤ t.K ^ 4 * t.b f := by
  unfold bent
  have a := s.dual ha
  rw [← tensorHom_id]
  refine (t.comp_le s.unit (s.tensor ha a) (s.tensor hb a) _ _).trans ?_
  refine (mul_le_mul_right (mul_le_mul' (t.good_le (t.cup ha))
    ((t.tensor_le ha hb a a _ _).trans
      (mul_le_mul_right (mul_le_mul_right (t.good_le (s.id a)) _) _))) _).trans_eq ?_
  ring

theorem unbend (f : A ⟶ B) :
    (λ_ A).inv ≫ bent f ▷ A ≫ (α_ B (Aᘁ : C) A).hom ≫
      B ◁ ε_ A (Aᘁ) ≫ (ρ_ B).hom = f := by
  calc
    _ = (λ_ A).inv ≫ η_ A (Aᘁ) ▷ A ≫ (α_ A (Aᘁ : C) A).hom ≫
        A ◁ ε_ A (Aᘁ) ≫ (ρ_ A).hom ≫ f := by
      rw [bent, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
        ← whisker_exchange_assoc, rightUnitor_naturality]
    _ = _ := by simp

theorem le_bent (ha : Word A) (hb : Word B) (f : A ⟶ B) :
    t.b f ≤ t.K ^ 6 * t.b (bent f) := by
  have a := s.dual ha
  have h : s.good (B ◁ ε_ A (Aᘁ)) := by
    rw [← id_tensorHom]
    exact s.prod (s.id hb) (t.eval ha)
  have hc := s.comp (s.assoc hb a ha).1 (s.comp h (t.right hb))
  conv_lhs => rw [← unbend (k := k) f, ← tensorHom_id]
  refine (t.comp_le ha (s.tensor s.unit ha) hb _ _).trans ?_
  have hp := t.tensor_le s.unit (s.tensor hb a) ha ha (bent f) (𝟙 A)
  have hp' := hp.trans (mul_le_mul_right (mul_le_mul_right (t.good_le (s.id ha)) _) _)
  have hh := (t.comp_le (s.tensor s.unit ha) (s.tensor (s.tensor hb a) ha) hb _ _).trans
    (mul_le_mul_right (mul_le_mul' hp' (t.good_le hc)) _)
  exact (mul_le_mul_right (mul_le_mul' (t.good_le (t.leftInv ha)) hh) _).trans_eq (by ring)

/-- The regrouping cost does not depend on how many crossings are used. -/
theorem le_of_related (ha : Word A) (hb : Word B) (hd : Word D) (he : Word E)
    {f : A ⟶ B} {g : D ⟶ E} (h : s.Related (bent f) (bent g)) :
    t.b f ≤ t.K ^ 12 * t.b g := by
  obtain ⟨e, h₁, -, eq⟩ := h.symm
  have hh := (t.comp_le s.unit (s.tensor he (s.dual hd)) (s.tensor hb (s.dual ha))
    (bent g) e.hom).trans (mul_le_mul_right (mul_le_mul' (t.bent_le hd he g) (t.good_le h₁)) _)
  rw [eq] at hh
  exact (t.le_bent ha hb f).trans ((mul_le_mul_right hh _).trans_eq (by ring))

/-- Both sides of the estimate for a regrouped product now follow from
(6.2) and the structural maps. The constant is independent of all words. -/
def blocks : BlockBounds Word where
  b := t.b
  K := t.K ^ 16
  one_le := one_le_pow₀ t.one_le
  tensor := s.tensor
  pos := t.pos
  zero := t.zero
  add_le := t.add_le
  comp_le := fun a b d f g ↦ (t.comp_le a b d f g).trans
    (mul_le_mul_left (le_self_pow₀ t.one_le (by decide : (16 : ℕ) ≠ 0)) _)
  pair_le := by
    intro A B D E ha hb hd he f g n
    have h := t.le_of_related (s.word (s.tensor ha hd) n) (s.word (s.tensor hb he) n)
      (s.tensor (s.word ha n) (s.word hd n)) (s.tensor (s.word hb n) (s.word he n))
      (s.regroup ha hb hd he f g n)
    have u := t.tensor_le (s.word ha n) (s.word hb n) (s.word hd n) (s.word he n)
      (doubleMap f n) (doubleMap g n)
    refine (h.trans (mul_le_mul_right u _)).trans ?_
    rw [← mul_assoc, ← pow_succ]
    exact mul_le_mul_left (pow_le_pow_right₀ t.one_le (by decide : 12 + 1 ≤ 16)) _
  le_pair := by
    intro A B D E ha hb hd he f g n
    have h := t.le_of_related (s.tensor (s.word ha n) (s.word hd n))
      (s.tensor (s.word hb n) (s.word he n)) (s.word (s.tensor ha hd) n)
      (s.word (s.tensor hb he) n) (s.regroup ha hb hd he f g n).symm
    have u := t.le_tensor (s.word ha n) (s.word hb n) (s.word hd n) (s.word he n)
      (doubleMap f n) (doubleMap g n)
    exact (u.trans (mul_le_mul_right h _)).trans_eq (by rw [← mul_assoc, ← pow_add])

/-- Integral arrows upstairs have uniformly bounded dyadic powers. -/
theorem good_powers {f : A ⟶ B} (h : s.good f) : t.blocks.BoundedPowers f := by
  refine ⟨t.K, fun n ↦ t.good_le ?_⟩
  induction n with
  | zero => exact h
  | succ n ih => exact s.prod ih ih

theorem structural : t.blocks.Structural p where
  unit := s.unit
  dual := s.dual
  id := fun a ↦ (t.good_le (s.id a)).trans (le_self_pow₀ t.one_le (by decide : (16 : ℕ) ≠ 0))
  assoc := fun a b d ↦ t.good_powers (s.assoc a b d).2
  cap := fun a ↦ t.good_powers (t.cap a)
  right := t.good_powers (t.right s.unit)
  rightInv := t.good_powers (t.rightInv s.unit)

/-- The word norm of Proposition 6.1, in multiplicative notation. -/
def norm : WordNormBounds p Word := t.blocks.normalize t.structural

theorem norm_scalar (ha : Word A) (hb : Word B) (a : k) (f : A ⟶ B) :
    t.norm.size (a • f) = v a * t.norm.size f :=
  t.blocks.size_smul v t.scalar ha hb a f

theorem norm_good {f : A ⟶ B} (hf : s.good f) : t.norm.size f ≤ 1 :=
  (t.good_powers hf).size_le

theorem norm_le (ha : Word A) (hb : Word B) (f : A ⟶ B) :
    t.norm.size f ≤ t.K ^ 16 * t.b f := (t.blocks.compare ha hb f).1

/-- Closing two morphisms in the normalized norm costs no constant. -/
theorem norm_trace (ha : Word A) (hb : Word B) (f : A ⟶ B) (g : B ⟶ A) :
    v (comparisonTrace k p.iso A (f ≫ g)) ≤ t.norm.size f * t.norm.size g := by
  apply le_of_dyadic_bound (t.K ^ 33)
  intro n
  have h : comparisonTrace k p.iso (doubleWord A n) (doubleMap (f ≫ g) n) =
      comparisonTrace k p.iso A (f ≫ g) ^ (2 ^ n : ℕ) := by
    induction n with
    | zero => rw [pow_zero, pow_one]; rfl
    | succ n ih =>
      exact (comparisonTrace_tensor k p (doubleMap (f ≫ g) n) (doubleMap (f ≫ g) n)).trans
        (by rw [ih, pow_succ, pow_mul, pow_two])
  rw [← map_pow, ← h, doubleMap_comp, mul_pow]
  refine (t.trace_le (s.word ha n) (s.word hb n) _ _).trans ?_
  change _ ≤ _ * (t.blocks.size f ^ (2 ^ n : ℕ) * t.blocks.size g ^ (2 ^ n : ℕ))
  refine (mul_le_mul_right (mul_le_mul' (t.blocks.le_size_pow ha hb f n)
    (t.blocks.le_size_pow hb ha g n)) _).trans_eq ?_
  change t.K * (t.K ^ 16 * _ * (t.K ^ 16 * _)) = _
  ring

/-- The opposite test map still detects the size within a uniform
constant. This is the other side of the trace-duality comparison in (6.1). -/
theorem norm_test (ha : Word A) (hb : Word B) (f : A ⟶ B) (hf : f ≠ 0) :
    ∃ g : B ⟶ A, 0 < t.norm.size g ∧ t.norm.size f * t.norm.size g ≤
      t.K ^ 33 * v (comparisonTrace k p.iso A (f ≫ g)) := by
  obtain ⟨g, hg, h⟩ := t.test ha hb f hf
  have hn : g ≠ 0 := by
    intro eq
    rw [eq, t.zero hb ha] at hg
    exact lt_irrefl _ hg
  refine ⟨g, t.norm.pos hb ha g hn, (mul_le_mul' (t.norm_le ha hb f) (t.norm_le hb ha g)).trans ?_⟩
  rw [mul_mul_mul_comm]
  exact (mul_le_mul_right h _).trans_eq (by ring)

end WordCoordinates
end CatLib.Frobenius
