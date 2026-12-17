/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:00:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylOffDiagonal

/-! # Words of quantum Weyl operators

A list represents a composite with its first letter applied last.
The operator is natural and transports weight spaces by the corresponding
word of simple reflections. Conjugating a divided power has a single
algebra representative on all integral weight modules. The construction
keeps the word as data and does not require independence of reduced words.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] (D : Datum k ι)

/-- Integral weight action of a word in the simple reflections. -/
def degree : List ι → (ι → ℤ) → (ι → ℤ)
  | [], a => a
  | i :: l, a => reflectedDegree D i (degree l a)

@[simp] theorem degree_nil (a : ι → ℤ) : degree D [] a = a := rfl

@[simp] theorem degree_cons (i : ι) (l : List ι) (a : ι → ℤ) :
    degree D (i :: l) a = reflectedDegree D i (degree D l a) := rfl

theorem degree_append (l m : List ι) (a : ι → ℤ) :
    degree D (l ++ m) a = degree D l (degree D m a) := by
  induction l <;> simp_all

theorem degree_add (l : List ι) (a b : ι → ℤ) :
    degree D l (a+b) = degree D l a + degree D l b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    ext j
    simp only [degree_cons, ih, Pi.add_apply, reflectedDegree]
    ring

@[simp] theorem degree_reverse (l : List ι) (a : ι → ℤ) :
    degree D l.reverse (degree D l a) = a := by
  induction l <;> simp_all [degree_append]

@[simp] theorem degree_reverse' (l : List ι) (a : ι → ℤ) :
    degree D l (degree D l.reverse a) = a := by
  simpa only [List.reverse_reverse] using degree_reverse D l.reverse a

variable {D} (X : WeightModule D) (hX : X.HasIntegralWeights)

/-- The ordered composition of the quantum Weyl operators. -/
def word : List ι → X.obj.V ≃ₗ[k] X.obj.V
  | [] => LinearEquiv.refl _ _
  | i :: l => (word l).trans (equiv X i hX)

@[simp] theorem word_nil : word X hX [] = LinearEquiv.refl _ _ := rfl

theorem word_cons (i : ι) (l : List ι) :
    word X hX (i :: l) = (word X hX l).trans (equiv X i hX) := rfl

theorem word_append (l m : List ι) :
    word X hX (l ++ m) = (word X hX m).trans (word X hX l) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, word_cons, ih, word_cons]; rfl

variable {X} {Y : WeightModule D} (hY : Y.HasIntegralWeights)

theorem word_natural (l : List ι) (f : X ⟶ Y) (x : X.obj.V) :
    f.val.hom.hom (word X hX l x) = word Y hY l (f.val.hom.hom x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [word_cons, word_cons, LinearEquiv.trans_apply, LinearEquiv.trans_apply, equiv_apply,
      natural, ih, equiv_apply]

theorem word_symm_natural (l : List ι) (f : X ⟶ Y) (x : X.obj.V) :
    f.val.hom.hom ((word X hX l).symm x) = (word Y hY l).symm (f.val.hom.hom x) := by
  apply (word Y hY l).injective
  rw [← word_natural hX hY, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem word_proj (l : List ι) (a : ι → ℤ) (x : X.obj.V) :
    X.p.proj (degree D l a) (word X hX l x) = word X hX l (X.p.proj a x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [word_cons, degree_cons, LinearEquiv.trans_apply, equiv_apply, proj, ih]; rfl

theorem word_symm_proj (l : List ι) (a : ι → ℤ) (x : X.obj.V) :
    X.p.proj (degree D l.reverse a) ((word X hX l).symm x) =
      (word X hX l).symm (X.p.proj a x) := by
  apply (word X hX l).injective
  rw [← word_proj, degree_reverse', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Conjugation is represented in the specialized algebra simultaneously
on all integral modules. -/
theorem word_conj_uniform (l : List ι) (f : Specialized D) :
    ∃ g : Specialized D, ∀ (X : WeightModule D) (hX : X.HasIntegralWeights),
      (word X hX l).conj (X.obj.ρ f) = X.obj.ρ g := by
  induction l with
  | nil => exact ⟨f, fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨g',hg'⟩ := conj_uniform i g
    refine ⟨g', fun X hX => ?_⟩
    rw [word_cons, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply, hg, hg']

/-- The divided root vector associated to a word and a simple node.
For words of length at least two, choose one simultaneous representative. -/
def rootVector (D : Datum k ι) (l : List ι) (s : Half) (j : ι) (n : ℕ) : Specialized D :=
  match l with
  | [] => dp D s j n
  | [i] => reflectedDP D i s j n
  | _ :: _ :: _ => (word_conj_uniform l (dp D s j n)).choose

@[simp] theorem rootVector_nil (s : Half) (j : ι) (n : ℕ) :
    rootVector D [] s j n = dp D s j n := rfl

@[simp] theorem rootVector_singleton (i : ι) (s : Half) (j : ι) (n : ℕ) :
    rootVector D [i] s j n = reflectedDP D i s j n := rfl

theorem word_conj_dp (l : List ι) (s : Half) (j : ι) (n : ℕ) :
    (word X hX l).conj (X.obj.ρ (dp D s j n)) = X.obj.ρ (rootVector D l s j n) := by
  match l with
  | [] => rfl
  | [i] => exact conj_dp i hX s j n
  | i :: t :: l => exact (word_conj_uniform (i :: t :: l) (dp D s j n)).choose_spec X hX

include hX in
theorem rootVector_shift (l : List ι) (s : Half) (j : ι) (n : ℕ)
    {a : ι → ℤ} {x : X.obj.V} (hx : X.p.proj a x = x) :
    X.p.proj (a + degree D l (displacement D s j n)) (X.obj.ρ (rootVector D l s j n) x) =
      X.obj.ρ (rootVector D l s j n) x := by
  have h := word_symm_proj hX l a x
  rw [hx] at h
  rw [← word_conj_dp hX, LinearEquiv.conj_apply_apply]
  have hp := X.proj_dp_of_proj h s j n
  have he := word_proj hX l (X.obj.ρ (dp D s j n) ((word X hX l).symm x))
    (a := degree D l.reverse a + displacement D s j n)
  rw [degree_add, degree_reverse', hp] at he
  exact he

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
