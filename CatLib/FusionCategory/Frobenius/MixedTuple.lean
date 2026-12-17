/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:10:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedInvariant

/-! # Complete contractions test all integral polynomial invariants

For a finite tuple of tensors, the positive and negative slots of each
color have separate multiplicities. A complete contraction selects a
list of tensors with repetition and a bijection of the positive and
negative slots in each color. This proves the invariant-evaluation step
of Lemma 5.3, before the passage from invariants to a lattice.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset MvPolynomial
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I S : Type*} {d : I → ℕ} {p q : S → I → ℕ} {K : Type*} [Field K]

abbrev Entry (d : I → ℕ) (p q : S → I → ℕ) :=
  Σ s, Words d (p s) × Words d (q s)

def part (x : Entry d p q → K) (s : S) : Mixed d (p s) (q s) K :=
  Matrix.of fun a b => x ⟨s, a, b⟩

omit [Field K] in
theorem part_ext {x y : Entry d p q → K} (h : ∀ s, part x s = part y s) : x = y := by
  funext ⟨s, a, b⟩
  exact congrArg (fun M => M a b) (h s)

variable [DecidableEq S]

def includeAt (s : S) : Mixed d (p s) (q s) K →ₗ[K] (Entry d p q → K) where
  toFun X z := (Pi.single (M := fun t => Mixed d (p t) (q t) K) s X z.1) z.2.1 z.2.2
  map_add' X Y := by
    funext ⟨t, a, b⟩
    by_cases h : t = s
    · subst t; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' k X := by
    funext ⟨t, a, b⟩
    by_cases h : t = s
    · subst t; simp
    · simp [Pi.single_eq_of_ne h]

theorem part_include (s t : S) (X : Mixed d (p s) (q s) K) :
    part (includeAt (p := p) (q := q) s X) t =
      Pi.single (M := fun u => Mixed d (p u) (q u) K) s X t := rfl

variable [Fintype I]

theorem include_single (s : S) (a : Words d (p s)) (b : Words d (q s)) :
    includeAt (p := p) (q := q) s (Matrix.single a b (1 : K)) =
      Pi.single (⟨s, a, b⟩ : Entry d p q) 1 := by
  funext ⟨t, i, j⟩
  by_cases he : t = s
  · subst t
    simp [includeAt, Matrix.single_apply, Pi.single_apply, eq_comm]
  · rw [Pi.single_eq_of_ne (by intro h; exact he (congrArg Sigma.fst h))]
    simp [includeAt, Pi.single_eq_of_ne he]

omit [Fintype I] in
theorem tuple_sum [Fintype S] (x : Entry d p q → K) :
    ∑ s, includeAt (p := p) (q := q) s (part x s) = x := by
  funext ⟨t, a, b⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single t]
  · simp [includeAt, part]
  · intro s hs
    simp [includeAt, Pi.single_eq_of_ne (Ne.symm hs)]

/-- Change of basis on the whole tuple, acting contragrediently on dual slots. -/
def changeBasis (p q : S → I → ℕ) (g : Matrices d K) :
    Module.End K (Entry d p q → K) where
  toFun x z := (tensorPower (p z.1) g * part x z.1 * tensorPower (q z.1) g⁻¹) z.2.1 z.2.2
  map_add' x y := by
    funext ⟨s, a, b⟩
    rw [show part (x + y) s = part x s + part y s by rfl, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' k x := by
    funext ⟨s, a, b⟩
    rw [show part (k • x) s = k • part x s by rfl, Matrix.mul_smul, Matrix.smul_mul]
    rfl

omit [DecidableEq S] in
theorem part_change (g : Matrices d K) (x : Entry d p q → K) (s : S) :
    part (changeBasis p q g x) s = tensorPower (p s) g * part x s * tensorPower (q s) g⁻¹ := rfl

theorem change_include (g : Matrices d K) (s : S) (X : Mixed d (p s) (q s) K) :
    changeBasis p q g (includeAt s X) =
      includeAt s (tensorPower (p s) g * X * tensorPower (q s) g⁻¹) := by
  apply part_ext
  intro t
  rw [part_change, part_include, part_include]
  by_cases h : t = s
  · subst t; simp
  · simp [Pi.single_eq_of_ne h]

variable [Fintype S] {w : AbsoluteValue K ℝ≥0}

def Contractions (w : AbsoluteValue K ℝ≥0) (x : Entry d p q → K) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ s : Fin r → S, ∀ h : total (q ∘ s) = total (p ∘ s),
    ∀ σ : Perms (total (p ∘ s)),
    w (pair (p := p ∘ s) (q := q ∘ s) (fun j => part x (s j))
      (h.symm ▸ tensorOp K d σ)) ≤ 1

def changes (d : I → ℕ) (p q : S → I → ℕ) (K : Type*) [Field K] :
    Set (Module.End K (Entry d p q → K)) :=
  {A | ∃ g : Matrices d K, (∀ i, (g i).det ≠ 0) ∧ A = changeBasis p q g}

variable [CharZero K]

theorem multilinear_test (hw : IsNonarchimedean w) {x : Entry d p q → K}
    (hx : Contractions w x) : Polarization.MultilinearTest w (changes d p q K) x := by
  intro r hr M hi hm
  conv =>
    lhs
    arg 2
    arg 2
    change fun _ : Fin r => x
    ext j
    rw [← tuple_sum x]
  rw [M.map_sum (fun (_ : Fin r) s => includeAt (p := p) (q := q) s (part x s))]
  apply Polarization.sum_unit hw
  intro s _
  let N := M.compLinearMap (fun j => includeAt (p := p) (q := q) (s j))
  apply integral_mixed (p := p ∘ s) (q := q ∘ s) N hw _ (fun j => part x (s j)) _ (hx r hr s)
  · intro g hg X
    have e := hi (changeBasis p q g) ⟨g, hg, rfl⟩ (fun j => includeAt (s j) (X j))
    simpa only [Function.comp_def, change_include, N, MultilinearMap.compLinearMap_apply] using e
  · intro b c
    change w (M (fun j => includeAt (p := p) (q := q) (s j)
      (Matrix.single (b j) (c j) 1))) ≤ 1
    simp_rw [include_single]
    exact hm (fun j => ⟨s j, b j, c j⟩)

/-- The complete contraction hypothesis of Lemma 5.3 implies integral
evaluation of every invariant polynomial with integral coefficients. -/
theorem of_contractions (hw : IsNonarchimedean w) {l : ℕ} (hl : l.Prime) (hwl : w l < 1)
    {x : Entry d p q → K} (hx : Contractions w x) {f : MvPolynomial (Entry d p q) K}
    (hc : ∀ a, w (f.coeff a) ≤ 1)
    (hi : ∀ g : Matrices d K, (∀ i, (g i).det ≠ 0) →
      ∀ y, eval (changeBasis p q g y) f = eval y f) :
    w (eval x f) ≤ 1 := by
  apply Polarization.integral_invariant hw hl hwl (multilinear_test hw hx) hc
  rintro _ ⟨g, hg, rfl⟩
  exact hi g hg

end CatLib.Frobenius.PlacePermutation
