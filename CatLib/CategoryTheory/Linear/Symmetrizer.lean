/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:25:42 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Symmetrization for an involutive Yang–Baxter operator

For an additive endofunctor `T` with an involution on `T ⋙ T`, form the
symmetrizer on `Tⁿ(V)` by inserting the first strand in each possible position.
This works integrally. The unnormalized operator `Sₙ` satisfies `Sₙ² = n! • Sₙ`.
Replacing the involution by its negative gives the antisymmetrizer.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §9.9.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Preadditive
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] (T : C ⥤ C)

/-- An involutive crossing on an endofunctor, satisfying `s₁ s₂ s₁ = s₂ s₁ s₂`. -/
structure InvolutiveCrossing where
  swap (V : C) : T.obj (T.obj V) ⟶ T.obj (T.obj V)
  natural {X Y : C} (f : X ⟶ Y) : T.map (T.map f) ≫ swap Y = swap X ≫ T.map (T.map f)
  square (V : C) : swap V ≫ swap V = 𝟙 _
  braid (V : C) : swap (T.obj V) ≫ T.map (swap V) ≫ swap (T.obj V) =
    T.map (swap V) ≫ swap (T.obj V) ≫ T.map (swap V)

namespace InvolutiveCrossing

/-- Right recursion for the objects `Tⁿ(V)`. -/
@[reducible] def power (V : C) : ℕ → C
  | 0 => V
  | n+1 => T.obj (power V n)

variable {T} (s : InvolutiveCrossing T) (V : C)

/-- Adjacent interchanges on the iterated functor. -/
inductive Adjacent : (n : ℕ) → (power T V n ⟶ power T V n) → Prop where
  | head (n : ℕ) : Adjacent (n+2) (s.swap (power T V n))
  | next {n : ℕ} {g : power T V n ⟶ power T V n} (h : Adjacent n g) :
      Adjacent (n+1) (T.map g)

variable [Preadditive C] [T.Additive]

/-- Sum of the `n+1` ways of inserting a new strand among `n` old ones. -/
def insert : (n : ℕ) → (power T V (n+1) ⟶ power T V (n+1))
  | 0 => 𝟙 _
  | n+1 => 𝟙 _ + s.swap (power T V n) ≫ T.map (insert n)

/-- The unnormalized sum of all permutations, with sign if `s` is negated. -/
def sum : (n : ℕ) → (power T V n ⟶ power T V n)
  | 0 => 𝟙 _
  | n+1 => T.map (sum n) ≫ s.insert V n

omit [Preadditive C] [T.Additive] in
theorem swap_natural {X Y : C} (g : X ⟶ Y) :
    T.map (T.map g) ≫ s.swap Y = s.swap X ≫ T.map (T.map g) :=
  s.natural g

variable (U : C ⥤ C) [U.Additive]

private theorem insert_head_aux (n : ℕ) {Z : C} (f : Z ⟶ U.obj (power T V (n+3)))
    (hf : f ≫ U.map (T.map (s.swap (power T V n))) = f) :
    f ≫ U.map (s.insert V (n+2)) ≫ U.map (s.swap (power T V (n+1))) =
      f ≫ U.map (s.insert V (n+2)) := by
  let a := U.map (s.swap (power T V (n+1)))
  let b := U.map (T.map (s.swap (power T V n)))
  let r := U.map (T.map (T.map (s.insert V n)))
  have comm : r ≫ a = a ≫ r := by
    simpa only [Functor.map_comp] using congrArg U.map (s.natural (s.insert V n))
  have braid : a ≫ b ≫ a = b ≫ a ≫ b := by
    simpa only [Functor.map_comp] using congrArg U.map (s.braid (power T V n))
  have ab : f ≫ a ≫ b ≫ r ≫ a = f ≫ a ≫ b ≫ r := by
    rw [comm, ← Category.assoc b a, ← Category.assoc a (b ≫ a),
      braid, Category.assoc, ← Category.assoc f b, show f ≫ b = f from hf, Category.assoc]
  have aa : a ≫ a = 𝟙 _ := by
    simpa only [Functor.map_comp, U.map_id] using congrArg U.map (s.square (power T V (n+1)))
  simp only [insert, power, Functor.map_add, U.map_id, T.map_id, Functor.map_comp]
  change f ≫ (𝟙 _ + a ≫ (𝟙 _ + b ≫ r)) ≫ a = f ≫ (𝟙 _ + a ≫ (𝟙 _ + b ≫ r))
  simp only [comp_add, add_comp, Category.assoc, Category.id_comp, Category.comp_id, ab, aa]
  rw [add_left_comm]

private theorem insert_head (n : ℕ) {Z : C} (f : Z ⟶ U.obj (power T V (n+2)))
    (hf : ∀ g, s.Adjacent V (n+1) g → f ≫ U.map (T.map g) = f) :
    f ≫ U.map (s.insert V (n+1)) ≫ U.map (s.swap (power T V n)) =
      f ≫ U.map (s.insert V (n+1)) := by
  cases n with
  | zero =>
    have sq := congrArg U.map (s.square V)
    simp only [Functor.map_comp, U.map_id] at sq
    simp only [insert, power, U.map_id, T.map_id, Functor.map_add, Category.comp_id,
      add_comp, Category.id_comp, sq]
    rw [add_comm]
  | succ n => exact s.insert_head_aux V U n f (hf _ (.head n))

/-- Insertion makes an invariant tail invariant in all positions. The outer
functor `U` allows the same statement inside a longer tensor word. -/
theorem insert_fixed (n : ℕ) {Z : C} (f : Z ⟶ U.obj (power T V (n+1)))
    (hf : ∀ g, s.Adjacent V n g → f ≫ U.map (T.map g) = f)
    (g) (hg : s.Adjacent V (n+1) g) :
    f ≫ U.map (s.insert V n) ≫ U.map g = f ≫ U.map (s.insert V n) := by
  induction n generalizing U with
  | zero => cases hg with | next h => cases h
  | succ n ih =>
    cases hg with
    | head => exact s.insert_head V U n f hf
    | @next _ g hg =>
      let a := U.map (s.swap (power T V n))
      have tail (w) (hw : s.Adjacent V n w) :
          (f ≫ a) ≫ U.map (T.map (T.map w)) = f ≫ a := by
        have comm := congrArg U.map (s.natural w)
        simp only [Functor.map_comp] at comm
        rw [Category.assoc, ← show _ = a ≫ _ from comm, ← Category.assoc, hf _ (.next hw)]
      have h := ih (T ⋙ U) (f ≫ a) tail g hg
      simp only [Functor.comp_map, Category.assoc] at h
      simp only [insert, power, U.map_id, Functor.map_add, Functor.map_comp, add_comp,
        comp_add, Category.id_comp, Category.comp_id, Category.assoc]
      exact congrArg₂ (· + ·) (hf g hg) h

/-- Each adjacent interchange fixes the image of `Sₙ`. -/
theorem sum_fixed (n : ℕ) (g) (hg : s.Adjacent V n g) : s.sum V n ≫ g = s.sum V n := by
  induction n with
  | zero => cases hg
  | succ n ih =>
    rw [sum, Category.assoc]
    apply s.insert_fixed V (𝟭 C) n _ _ g hg
    intro w hw
    exact (T.map_comp _ _).symm.trans (congrArg T.map (ih w hw))

/-- Inserting an additional strand into an invariant word multiplies by `n+1`. -/
theorem comp_insert (n : ℕ) {Z : C} (f : Z ⟶ U.obj (power T V (n+1)))
    (hf : ∀ g, s.Adjacent V (n+1) g → f ≫ U.map g = f) :
    f ≫ U.map (s.insert V n) = (n+1) • f := by
  induction n generalizing U with
  | zero => simp only [insert, U.map_id, Category.comp_id, zero_add, one_smul]
  | succ n ih =>
    have e := ih (T ⋙ U) f (fun g hg => hf _ (.next hg))
    rw [insert, U.map_add, U.map_id, U.map_comp, comp_add, Category.comp_id,
      ← Category.assoc, hf _ (.head n)]
    exact (congrArg (f + ·) e).trans ((add_comm f _).trans (succ_nsmul f (n+1)).symm)

/-- An invariant arrow is multiplied by `n!` under symmetrization. -/
theorem comp_sum (n : ℕ) {Z : C} (f : Z ⟶ U.obj (power T V n))
    (hf : ∀ g, s.Adjacent V n g → f ≫ U.map g = f) :
    f ≫ U.map (s.sum V n) = n.factorial • f := by
  induction n generalizing U with
  | zero => simp [sum]
  | succ n ih =>
    have e : f ≫ U.map (T.map (s.sum V n)) = n.factorial • f :=
      ih (T ⋙ U) f (fun g hg => hf _ (.next hg))
    rw [sum, U.map_comp, ← Category.assoc, e, nsmul_comp, s.comp_insert V U n f hf,
      smul_smul, Nat.factorial_succ, mul_comm]

/-- The quadratic identity `Sₙ² = n! • Sₙ` holds without a characteristic assumption. -/
theorem sum_sq (n : ℕ) : s.sum V n ≫ s.sum V n = n.factorial • s.sum V n :=
  s.comp_sum V (𝟭 C) n _ (s.sum_fixed V n)

section Linear
variable (k : Type*) [Field k] [Linear k C]

/-- The normalized projector `eₙ = (n!)⁻¹ Sₙ`. -/
def projector (n : ℕ) : power T V n ⟶ power T V n :=
  (n.factorial : k)⁻¹ • s.sum V n

theorem projector_idempotent (n : ℕ) :
    s.projector V k n ≫ s.projector V k n = s.projector V k n := by
  rw [projector, Linear.smul_comp, Linear.comp_smul, sum_sq, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, smul_smul, mul_assoc]
  by_cases h : (n.factorial : k) = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h, mul_one]

/-- The projector takes values in the subspace of invariants. -/
theorem projector_fixed (n : ℕ) (g) (hg : s.Adjacent V n g) :
    s.projector V k n ≫ g = s.projector V k n := by
  rw [projector, Linear.smul_comp, sum_fixed _ _ _ _ hg]

/-- If `n!` is invertible, the projector fixes every invariant arrow. -/
theorem comp_projector (n : ℕ) (hn : (n.factorial : k) ≠ 0)
    {Z : C} (f : Z ⟶ power T V n) (hf : ∀ g, s.Adjacent V n g → f ≫ g = f) :
    f ≫ s.projector V k n = f := by
  rw [projector, Linear.comp_smul, show f ≫ s.sum V n = _ from s.comp_sum V (𝟭 C) n f hf,
    ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn]

end Linear

/-- Negating each interchange changes symmetrization to alternation. -/
def neg : InvolutiveCrossing T where
  swap X := -s.swap X
  natural f := by simp only [comp_neg, neg_comp, s.natural]
  square X := by simp [s.square]
  braid X := by simp only [T.map_neg, neg_comp, comp_neg, neg_neg, s.braid]

end InvolutiveCrossing
end CatLib
