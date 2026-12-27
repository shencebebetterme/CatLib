/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Garside/GroupNormalForm, Garside/LeftCanonicalForm.
-/
module

public import CatLib.GroupTheory.Garside.Structure
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import CatLib.GroupTheory.Garside.Bounds

@[expose] public section

/-!
# The greedy normal form in a Garside structure

In a Garside structure (`CatLib.GroupTheory.Garside.Structure`) a list of simple elements is
*greedy* when no factor is trivial and each factor is the head of its product with the next one.
This file proves:

* `IsGarside.exists_isGreedy`, `IsGarside.isGreedy_unique`: every positive element is the
  product of exactly one greedy list;
* `IsGarside.exists_normal_form`, `IsGarside.normal_form_unique`: every element of the group is
  `Δ ^ u * l.prod` for exactly one integer `u` and one greedy list `l` without the factor `Δ`;
* `IsGarside.zpow_prefix_normal_form_iff`: `Δ ^ r` is a prefix of `Δ ^ u * l.prod` exactly when
  `r ≤ u` (the infimum is `u`);
* `IsGarside.normal_form_prefix_zpow_iff`: `Δ ^ u * l.prod` is a prefix of `Δ ^ s` exactly when
  `u + l.length ≤ s` (the supremum is `u + l.length`);
* `IsGarside.isGreedy_length_le`: the greedy list has the least number of factors among all
  factorisations into simple elements.
-/

namespace CatLib.Garside

variable {G : Type*} [Group G]

/-- A list of simple elements is greedy: no factor is trivial and each factor is the head of
its product with the next factor. -/
def IsGreedy (P : Submonoid G) (Δ : G) (l : List G) : Prop :=
  (∀ A ∈ l, IsSimple P Δ A ∧ A ≠ 1) ∧ l.IsChain fun A B => IsHead P Δ (A * B) A

/-- The empty list is greedy. -/
theorem isGreedy_nil {P : Submonoid G} {Δ : G} : IsGreedy P Δ ([] : List G) :=
  ⟨fun _ h => absurd h List.not_mem_nil, List.IsChain.nil⟩

/-- The tail of a greedy list is greedy. -/
theorem IsGreedy.tail {P : Submonoid G} {Δ : G} {A : G} {l : List G}
    (hl : IsGreedy P Δ (A :: l)) : IsGreedy P Δ l := by
  refine ⟨fun B hB => hl.1 B (List.mem_cons_of_mem _ hB), ?_⟩
  cases l with
  | nil => exact List.IsChain.nil
  | cons B l => exact (List.isChain_cons_cons.1 hl.2).2

/-- The factors of a greedy list are simple. -/
theorem IsGreedy.isSimple {P : Submonoid G} {Δ : G} {l : List G} (hl : IsGreedy P Δ l) :
    ∀ A ∈ l, IsSimple P Δ A :=
  fun A hA => (hl.1 A hA).1

/-- A product of simple elements is positive. -/
theorem list_prod_mem_of_isSimple {P : Submonoid G} {Δ : G} {l : List G}
    (hl : ∀ A ∈ l, IsSimple P Δ A) : l.prod ∈ P :=
  list_prod_mem fun A hA => (hl A hA).1

namespace IsGarside

variable {P : Submonoid G} {Δ : G} {ℓ : G → ℤ}

/-- The first factor of a greedy list is the head of its product. -/
theorem isHead_prod_of_isGreedy (h : IsGarside P Δ ℓ) {A : G} {l : List G}
    (hl : IsGreedy P Δ (A :: l)) : IsHead P Δ (A :: l).prod A := by
  induction l generalizing A with
  | nil =>
    simpa using isHead_self (hl.1 A List.mem_cons_self).1
  | cons B l ih =>
    have hB : IsHead P Δ (B :: l).prod B := ih hl.tail
    have hAB : IsHead P Δ (A * B) A := (List.isChain_cons_cons.1 hl.2).1
    have hA : IsSimple P Δ A := (hl.1 A List.mem_cons_self).1
    have hprod : (B :: l).prod ∈ P := list_prod_mem_of_isSimple hl.tail.isSimple
    rw [List.prod_cons]
    exact h.isHead_mul_head hA.1 hprod hB hAB

/-- A greedy list with trivial product is empty. -/
theorem eq_nil_of_isGreedy_of_prod_eq_one (h : IsGarside P Δ ℓ) {l : List G}
    (hl : IsGreedy P Δ l) (h1 : l.prod = 1) : l = [] := by
  cases l with
  | nil => rfl
  | cons A l =>
    exfalso
    have hA := h.isHead_prod_of_isGreedy hl
    rw [h1] at hA
    have hA1 : Prefix P 1 A := prefix_one_iff.2 hA.1.1
    exact (hl.1 A List.mem_cons_self).2 (h.prefix_antisymm hA.2.1 hA1)

/-- Every positive element is the product of a greedy list. -/
theorem exists_isGreedy (h : IsGarside P Δ ℓ) {x : G} (hx : x ∈ P) :
    ∃ l, IsGreedy P Δ l ∧ l.prod = x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ℓ x ≤ n := ⟨(ℓ x).toNat, Int.self_le_toNat _⟩
  induction n generalizing x with
  | zero =>
    have : x = 1 := h.eq_one_of_len_nonpos hx (by simpa using hn)
    exact ⟨[], isGreedy_nil, by simp [this]⟩
  | succ n ih =>
    by_cases hx1 : x = 1
    · exact ⟨[], isGreedy_nil, by simp [hx1]⟩
    obtain ⟨a, ha⟩ := h.exists_isHead hx
    have ha1 : a ≠ 1 := h.isHead_ne_one ha hx hx1
    have hy : a⁻¹ * x ∈ P := ha.2.1
    have hly : ℓ (a⁻¹ * x) ≤ n := by
      have := h.len_pos a ha.1.1 ha1
      rw [h.len_mul, h.len_inv]
      push_cast at hn
      linarith
    obtain ⟨l, hl, hlprod⟩ := ih hy hly
    refine ⟨a :: l, ⟨?_, ?_⟩, by rw [List.prod_cons, hlprod]; group⟩
    · intro A hA
      rcases List.mem_cons.1 hA with rfl | hA
      · exact ⟨ha.1, ha1⟩
      · exact hl.1 A hA
    · cases l with
      | nil => exact List.IsChain.singleton a
      | cons B l =>
        refine List.isChain_cons_cons.2 ⟨?_, hl.2⟩
        have hB : IsHead P Δ (B :: l).prod B := h.isHead_prod_of_isGreedy hl
        refine ⟨ha.1, prefix_mul_right a hB.1.1, ?_⟩
        intro s hs hsab
        apply ha.2.2 s hs
        have h₁ : Prefix P (a * B) (a * (B :: l).prod) :=
          (prefix_mul_left_iff a B _).2 hB.2.1
        have h₂ : a * (B :: l).prod = x := by rw [hlprod]; group
        rw [h₂] at h₁
        exact hsab.trans h₁

/-- Two greedy lists with the same product are equal. -/
theorem isGreedy_unique (h : IsGarside P Δ ℓ) {l l' : List G} (hl : IsGreedy P Δ l)
    (hl' : IsGreedy P Δ l') (hprod : l.prod = l'.prod) : l = l' := by
  induction l generalizing l' with
  | nil =>
    exact (h.eq_nil_of_isGreedy_of_prod_eq_one hl' (by simpa using hprod.symm)).symm
  | cons A l ih =>
    cases l' with
    | nil => exact h.eq_nil_of_isGreedy_of_prod_eq_one hl (by simpa using hprod)
    | cons B l' =>
      have hA := h.isHead_prod_of_isGreedy hl
      have hB := h.isHead_prod_of_isGreedy hl'
      rw [hprod] at hA
      have hAB : A = B := h.isHead_unique hA hB
      subst hAB
      rw [List.prod_cons, List.prod_cons] at hprod
      rw [ih hl.tail hl'.tail (mul_left_cancel hprod)]

/-- `Δ` is not a prefix of the product of a greedy list without the factor `Δ`. -/
theorem not_delta_prefix_of_isGreedy (h : IsGarside P Δ ℓ) {l : List G} (hl : IsGreedy P Δ l)
    (hΔ : ∀ A ∈ l, A ≠ Δ) : ¬ Prefix P Δ l.prod := by
  intro hpre
  cases l with
  | nil =>
    rw [List.prod_nil] at hpre
    exact h.delta_ne_one (h.prefix_antisymm hpre (prefix_one_iff.2 h.delta_mem))
  | cons A l =>
    have hA := h.isHead_prod_of_isGreedy hl
    exact hΔ A List.mem_cons_self (h.isHead_eq_delta hA hpre)

/-- If `Δ` is not a prefix of the product of a list of positive elements, then `Δ` is not one
of the factors. -/
theorem ne_delta_of_not_delta_prefix (h : IsGarside P Δ ℓ) {l : List G}
    (hl : ∀ A ∈ l, IsSimple P Δ A) (hpre : ¬ Prefix P Δ l.prod) : ∀ A ∈ l, A ≠ Δ := by
  intro A hA hAΔ
  subst hAΔ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hA
  apply hpre
  have h₁ : l₁.prod ∈ P := list_prod_mem_of_isSimple fun B hB => hl B (by simp [hB])
  have h₂ : l₂.prod ∈ P := list_prod_mem_of_isSimple fun B hB => hl B (by simp [hB])
  have e : A⁻¹ * (l₁ ++ A :: l₂).prod = A⁻¹ * l₁.prod * A * l₂.prod := by
    rw [List.prod_append, List.prod_cons]; group
  rw [Prefix, e]
  exact Submonoid.mul_mem _ (h.conj_mem _ h₁) h₂

/-- For every element `W` there is a greatest power of `Δ` that is a prefix of `W`. -/
theorem exists_greatest_zpow_prefix (h : IsGarside P Δ ℓ) (W : G) :
    ∃ u : ℤ, Prefix P (Δ ^ u) W ∧ ∀ r : ℤ, Prefix P (Δ ^ r) W → r ≤ u := by
  have hbd : ∀ r : ℤ, Prefix P (Δ ^ r) W → r ≤ max (ℓ W) 0 := by
    intro r hr
    have h₁ := h.len_le_of_prefix hr
    rw [h.len_zpow] at h₁
    have h₂ := h.len_delta_pos
    by_contra hlt
    rw [not_le] at hlt
    have h₃ : 0 < r := lt_of_le_of_lt (le_max_right _ _) hlt
    have h₄ : ℓ W < r := lt_of_le_of_lt (le_max_left _ _) hlt
    nlinarith
  obtain ⟨k, hk⟩ := h.exists_zpow_prefix W
  exact Int.exists_greatest_of_bdd ⟨_, hbd⟩ ⟨_, hk⟩

/-- A power `Δ ^ r` is a prefix of `Δ ^ u * x`, for positive `x` without the prefix `Δ`, exactly
when `r ≤ u`. -/
theorem zpow_prefix_zpow_mul_iff (h : IsGarside P Δ ℓ) {x : G} (hx : x ∈ P)
    (hΔ : ¬ Prefix P Δ x) (r u : ℤ) : Prefix P (Δ ^ r) (Δ ^ u * x) ↔ r ≤ u := by
  constructor
  · intro hr
    by_contra hlt
    rw [not_le] at hlt
    apply hΔ
    have h₁ : Prefix P (Δ ^ (u + 1)) (Δ ^ u * x) := (h.prefix_zpow_zpow (by linarith)).trans hr
    rw [zpow_add_one] at h₁
    exact (prefix_mul_left_iff (Δ ^ u) Δ x).1 h₁
  · intro hr
    exact (h.prefix_zpow_zpow hr).trans (prefix_mul_right _ hx)

/-- **Existence of the normal form**: every element is `Δ ^ u * l.prod` for an integer `u` and
a greedy list `l` without the factor `Δ`. -/
theorem exists_normal_form (h : IsGarside P Δ ℓ) (W : G) :
    ∃ (u : ℤ) (l : List G), IsGreedy P Δ l ∧ (∀ A ∈ l, A ≠ Δ) ∧ W = Δ ^ u * l.prod := by
  obtain ⟨u, hu, hmax⟩ := h.exists_greatest_zpow_prefix W
  have hx : (Δ ^ u)⁻¹ * W ∈ P := hu
  obtain ⟨l, hl, hlprod⟩ := h.exists_isGreedy hx
  refine ⟨u, l, hl, ?_, by rw [hlprod]; group⟩
  apply h.ne_delta_of_not_delta_prefix hl.isSimple
  rw [hlprod]
  intro hpre
  have h₁ : Prefix P (Δ ^ (u + 1)) W := by
    have := (prefix_mul_left_iff (Δ ^ u) Δ ((Δ ^ u)⁻¹ * W)).2 hpre
    rw [zpow_add_one]
    have e : Δ ^ u * ((Δ ^ u)⁻¹ * W) = W := by group
    rwa [e] at this
  have := hmax _ h₁
  linarith

/-- In a normal form `Δ ^ u * l.prod`, the power `Δ ^ r` is a prefix exactly when `r ≤ u`. -/
theorem zpow_prefix_normal_form_iff (h : IsGarside P Δ ℓ) {l : List G} (hl : IsGreedy P Δ l)
    (hΔ : ∀ A ∈ l, A ≠ Δ) (r u : ℤ) : Prefix P (Δ ^ r) (Δ ^ u * l.prod) ↔ r ≤ u :=
  h.zpow_prefix_zpow_mul_iff (list_prod_mem_of_isSimple hl.isSimple)
    (h.not_delta_prefix_of_isGreedy hl hΔ) r u

/-- **Uniqueness of the normal form.** -/
theorem normal_form_unique (h : IsGarside P Δ ℓ) {u u' : ℤ} {l l' : List G}
    (hl : IsGreedy P Δ l) (hΔ : ∀ A ∈ l, A ≠ Δ) (hl' : IsGreedy P Δ l')
    (hΔ' : ∀ A ∈ l', A ≠ Δ) (heq : Δ ^ u * l.prod = Δ ^ u' * l'.prod) : u = u' ∧ l = l' := by
  have h₁ : u ≤ u' := by
    rw [← h.zpow_prefix_normal_form_iff hl' hΔ' u u', ← heq,
      h.zpow_prefix_normal_form_iff hl hΔ]
  have h₂ : u' ≤ u := by
    rw [← h.zpow_prefix_normal_form_iff hl hΔ u' u, heq,
      h.zpow_prefix_normal_form_iff hl' hΔ']
  have huu : u = u' := le_antisymm h₁ h₂
  subst huu
  exact ⟨rfl, h.isGreedy_unique hl hl' (mul_left_cancel heq)⟩

/-- Dividing a product of `k` simple elements on the left by a positive prefix leaves a
product of `k` simple elements. -/
theorem exists_simples_of_prefix_prod (h : IsGarside P Δ ℓ) {l : List G}
    (hl : ∀ A ∈ l, IsSimple P Δ A) {c : G} (hc : c ∈ P) (hpre : Prefix P c l.prod) :
    ∃ l' : List G, l'.length = l.length ∧ (∀ A ∈ l', IsSimple P Δ A) ∧
      l'.prod = c⁻¹ * l.prod := by
  induction l generalizing c with
  | nil =>
    rw [List.prod_nil] at hpre
    have : c = 1 := h.prefix_antisymm hpre (prefix_one_iff.2 hc)
    exact ⟨[], rfl, fun _ hA => absurd hA List.not_mem_nil, by simp [this]⟩
  | cons B l ih =>
    have hB : IsSimple P Δ B := hl B List.mem_cons_self
    have hl' : ∀ A ∈ l, IsSimple P Δ A := fun A hA => hl A (List.mem_cons_of_mem _ hA)
    obtain ⟨t, e, ht, he, hte, hmin⟩ := h.exists_complement hc hB
    rw [List.prod_cons] at hpre
    have h₁ : Prefix P (c * t) (B * l.prod) :=
      hmin _ hpre (prefix_mul_right B (list_prod_mem_of_isSimple hl'))
    rw [hte] at h₁
    have h₂ : Prefix P e l.prod := (prefix_mul_left_iff B e _).1 h₁
    obtain ⟨l'', hlen, hsimple, hprod⟩ := ih hl' he h₂
    refine ⟨t :: l'', by simp [hlen], ?_, ?_⟩
    · intro A hA
      rcases List.mem_cons.1 hA with rfl | hA
      · exact ht
      · exact hsimple A hA
    · rw [List.prod_cons, List.prod_cons, hprod]
      have e₁ : t = c⁻¹ * (B * e) := by rw [← hte]; group
      rw [e₁]
      group

/-- A product of `k` simple elements is a prefix of `Δ ^ k`. -/
theorem prod_simples_prefix_pow (h : IsGarside P Δ ℓ) {l : List G}
    (hl : ∀ A ∈ l, IsSimple P Δ A) : Prefix P l.prod (Δ ^ l.length) := by
  induction l with
  | nil => simpa using prefix_refl P (1 : G)
  | cons A l ih =>
    have hA : IsSimple P Δ A := hl A List.mem_cons_self
    have hl' : ∀ B ∈ l, IsSimple P Δ B := fun B hB => hl B (List.mem_cons_of_mem _ hB)
    have h₁ : Prefix P (A * l.prod) (A * Δ ^ l.length) :=
      (prefix_mul_left_iff A _ _).2 (ih hl')
    have h₂ : Prefix P (A * Δ ^ l.length) (Δ ^ (l.length + 1)) := by
      have := h.conj_pow_mem l.length hA.2
      have e : (A * Δ ^ l.length)⁻¹ * Δ ^ (l.length + 1) =
          (Δ ^ l.length)⁻¹ * (A⁻¹ * Δ) * Δ ^ l.length := by
        rw [pow_succ']; group
      rw [Prefix, e]
      exact this
    rw [List.prod_cons, List.length_cons]
    exact h₁.trans h₂

/-- A positive prefix of `Δ ^ k` is a product of `k` simple elements. -/
theorem exists_simples_of_prefix_pow (h : IsGarside P Δ ℓ) {x : G} (hx : x ∈ P) {k : ℕ}
    (hpre : Prefix P x (Δ ^ k)) :
    ∃ l : List G, l.length = k ∧ (∀ A ∈ l, IsSimple P Δ A) ∧ l.prod = x := by
  have hd : Prefix P (x⁻¹ * Δ ^ k) (List.replicate k Δ).prod := by
    have := h.conj_pow_mem k hx
    have e : (x⁻¹ * Δ ^ k)⁻¹ * (List.replicate k Δ).prod = (Δ ^ k)⁻¹ * x * Δ ^ k := by
      rw [List.prod_replicate]; group
    rw [Prefix, e]
    exact this
  obtain ⟨l', hlen, hsimple, hprod⟩ := h.exists_simples_of_prefix_prod
    (l := List.replicate k Δ)
    (fun A hA => by rw [List.eq_of_mem_replicate hA]; exact h.isSimple_delta) hpre hd
  refine ⟨l'.map fun A => Δ ^ k * A * (Δ ^ k)⁻¹, by simp [hlen], ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
    have := h.isSimple_conj_zpow (-(k : ℤ)) (hsimple B hB)
    simpa [zpow_neg] using this
  · have e : ∀ l : List G, (l.map fun A => Δ ^ k * A * (Δ ^ k)⁻¹).prod =
        Δ ^ k * l.prod * (Δ ^ k)⁻¹ := by
      intro l
      induction l with
      | nil => simp
      | cons A l ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons]; group
    rw [e, hprod, List.prod_replicate]
    group

/-- **The greedy list is shortest**: a greedy list has at most as many factors as any list of
simple elements with the same product. -/
theorem isGreedy_length_le (h : IsGarside P Δ ℓ) {l l' : List G} (hl : IsGreedy P Δ l)
    (hl' : ∀ A ∈ l', IsSimple P Δ A) (hprod : l.prod = l'.prod) : l.length ≤ l'.length := by
  induction l generalizing l' with
  | nil => simp
  | cons A l ih =>
    cases l' with
    | nil =>
      exact absurd (h.eq_nil_of_isGreedy_of_prod_eq_one hl (by simpa using hprod)) (by simp)
    | cons B l' =>
      have hB : IsSimple P Δ B := hl' B List.mem_cons_self
      have hl'' : ∀ C ∈ l', IsSimple P Δ C := fun C hC => hl' C (List.mem_cons_of_mem _ hC)
      have hA := h.isHead_prod_of_isGreedy hl
      rw [hprod, List.prod_cons] at hA
      have hBA : Prefix P B A :=
        hA.2.2 B hB (prefix_mul_right B (list_prod_mem_of_isSimple hl''))
      have hc : Prefix P (B⁻¹ * A) l'.prod := by
        have e : (B⁻¹ * A)⁻¹ * l'.prod = A⁻¹ * (B * l'.prod) := by group
        rw [Prefix, e]
        exact hA.2.1
      obtain ⟨l₂, hlen, hsimple, hprod₂⟩ := h.exists_simples_of_prefix_prod hl'' hBA hc
      have hprod₃ : l.prod = l₂.prod := by
        rw [hprod₂]
        rw [List.prod_cons, List.prod_cons] at hprod
        have e : (B⁻¹ * A)⁻¹ * l'.prod = A⁻¹ * (B * l'.prod) := by group
        rw [e, ← hprod]
        group
      have := ih hl.tail hsimple hprod₃
      simp only [List.length_cons]
      omega

/-- The normal form `Δ ^ u * l.prod` is a prefix of `Δ ^ s` exactly when `u + l.length ≤ s`. -/
theorem normal_form_prefix_zpow_iff (h : IsGarside P Δ ℓ) {l : List G} (hl : IsGreedy P Δ l)
    (u s : ℤ) : Prefix P (Δ ^ u * l.prod) (Δ ^ s) ↔ u + l.length ≤ s := by
  constructor
  · intro hpre
    have h₁ : Prefix P l.prod (Δ ^ (s - u)) := by
      have e : Δ ^ s = Δ ^ u * Δ ^ (s - u) := by rw [← zpow_add]; congr 1; ring
      rw [e] at hpre
      exact (prefix_mul_left_iff (Δ ^ u) _ _).1 hpre
    have hx : l.prod ∈ P := list_prod_mem_of_isSimple hl.isSimple
    have h₂ : 0 ≤ s - u := by
      by_contra hneg
      rw [not_le] at hneg
      have h₃ := h.len_le_of_prefix h₁
      rw [h.len_zpow] at h₃
      have h₄ := h.len_nonneg hx
      have h₅ := h.len_delta_pos
      nlinarith
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h₂
    rw [hk, zpow_natCast] at h₁
    obtain ⟨l', hlen, hsimple, hprod⟩ := h.exists_simples_of_prefix_pow hx h₁
    have := h.isGreedy_length_le hl hsimple hprod.symm
    rw [hlen] at this
    have : (l.length : ℤ) ≤ k := by exact_mod_cast this
    linarith
  · intro hle
    have h₁ : Prefix P (Δ ^ u * l.prod) (Δ ^ u * Δ ^ l.length) :=
      (prefix_mul_left_iff (Δ ^ u) _ _).2 (h.prod_simples_prefix_pow hl.isSimple)
    have e : Δ ^ u * Δ ^ l.length = Δ ^ (u + l.length) := by
      rw [zpow_add, zpow_natCast]
    rw [e] at h₁
    exact h₁.trans (h.prefix_zpow_zpow hle)

end IsGarside

end CatLib.Garside

/-!
# The left-canonical form in a group with a Garside structure

Let `S` be a set of generators of a group, `Δ` an element and `ℓ` a length function satisfying
the hypotheses `Garside.Summit.Hyp S Δ ℓ`. The monoid generated by `S` is then a Garside
structure in the sense of `Garside.IsGarside` (`Hyp.isGarside`), and the greedy normal form of
`CatLib.GroupTheory.Garside.NormalForm` is the left-canonical form of `CatLib.GroupTheory.Garside`:

* `Hyp.natCast_positiveLength`: on positive elements the word length is the length `ℓ`;
* `Hyp.isLeftWeighted_iff`: a pair of simple elements is left-weighted exactly when its first
  factor is the head of its product;
* `Hyp.isLeftWeighted_iff_forall_positiveLength_le`: the form of Birman, Ko and Lee, no
  factorisation of the product into two simple elements has a longer first factor;
* `Hyp.isLeftCanonicalForm_iff`: left-canonical forms are greedy normal forms;
* `Hyp.existsUnique_isLeftCanonicalForm`: every element has exactly one left-canonical form;
* `Hyp.inf_eq_of_isLeftCanonicalForm`, `Hyp.sup_eq_of_isLeftCanonicalForm`,
  `Hyp.canonicalLength_eq_of_isLeftCanonicalForm`: the left-canonical form `Δ ^ u * l.prod`
  has infimum `u`, supremum `u + l.length` and canonical length `l.length`;
* `Hyp.canonicalLength_eq_sup_sub_inf`: the canonical length is the supremum minus the infimum.
-/

namespace CatLib.Garside

namespace Summit

namespace Hyp

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- A nontrivial element of the monoid generated by `S` has a left factor in `S`. -/
theorem exists_gen_mul (_h : Hyp S Δ ℓ) {x : G} (hx : x ∈ Submonoid.closure S) :
    x = 1 ∨ ∃ s ∈ S, s⁻¹ * x ∈ Submonoid.closure S := by
  induction hx using Submonoid.closure_induction with
  | mem s hs => exact Or.inr ⟨s, hs, by simp⟩
  | one => exact Or.inl rfl
  | mul x y _ hy ihx ihy =>
    rcases ihx with rfl | ⟨s, hs, hsx⟩
    · rw [one_mul]
      exact ihy
    · refine Or.inr ⟨s, hs, ?_⟩
      rw [← mul_assoc]
      exact Submonoid.mul_mem _ hsx hy

/-- The generators are not trivial. -/
theorem gen_ne_one (h : Hyp S Δ ℓ) {s : G} (hs : s ∈ S) : s ≠ 1 := by
  intro e
  have := h.len_gen s hs
  rw [e, h.len_one] at this
  exact zero_ne_one this

/-- Under the hypotheses `Hyp S Δ ℓ`, the monoid generated by `S` is a Garside structure. -/
theorem isGarside (h : Hyp S Δ ℓ) : IsGarside (Submonoid.closure S) Δ ℓ where
  len_mul := h.len_mul
  len_pos := fun x hx hx1 =>
    lt_of_le_of_ne (h.len_nonneg hx).1 fun e => hx1 ((h.len_nonneg hx).2 e.symm)
  delta_mem := h.delta_mem
  delta_ne_one := by
    intro e
    have := h.len_delta_pos
    rw [e, h.len_one] at this
    exact lt_irrefl _ this
  conj_mem := fun _ hx => h.conj_mem hx
  conj_mem' := fun _ hx => h.conj_mem' hx
  exists_pow_mul_mem := fun g => by
    obtain ⟨k, hk, -⟩ := h.exists_pow_mul_mem_both g
    exact ⟨k, hk⟩
  exists_lcm := fun a ha b hb _ _ _ => h.lcm a ha b hb
  exists_simple_prefix := fun x hx hx1 => by
    rcases h.exists_gen_mul hx with rfl | ⟨s, hs, hsx⟩
    · exact absurd rfl hx1
    · exact ⟨s, ⟨Submonoid.subset_closure hs, h.simple s hs⟩, h.gen_ne_one hs, hsx⟩

/-- The length of a product of generators is its number of factors. -/
theorem len_list_prod (h : Hyp S Δ ℓ) {l : List G} (hl : ∀ y ∈ l, y ∈ S) :
    ℓ l.prod = l.length := by
  induction l with
  | nil => simpa using h.len_one
  | cons a l ih =>
    rw [List.prod_cons, h.len_mul, h.len_gen a (hl a List.mem_cons_self),
      ih fun y hy => hl y (List.mem_cons_of_mem _ hy), List.length_cons]
    push_cast
    ring

/-- On the monoid generated by `S`, the word length is the length function `ℓ`. -/
theorem natCast_positiveLength (h : Hyp S Δ ℓ) {x : G} (hx : x ∈ Submonoid.closure S) :
    (positiveLength S x : ℤ) = ℓ x := by
  obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hx
  have hset : {k : ℕ | ∃ l : List G, l.length = k ∧ (∀ y ∈ l, y ∈ S) ∧ l.prod = x} =
      {l.length} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l', rfl, hl', hprod'⟩
      have h₁ := h.len_list_prod hl'
      have h₂ := h.len_list_prod hl
      rw [hprod'] at h₁
      rw [hprod] at h₂
      exact_mod_cast h₁.symm.trans h₂
    · rintro rfl
      exact ⟨l, rfl, hl, hprod⟩
  rw [positiveLength, hset, csInf_singleton, ← h.len_list_prod hl, hprod]

/-- A pair of simple elements is left-weighted exactly when the first factor is the head of the
product. -/
theorem isLeftWeighted_iff (_h : Hyp S Δ ℓ) {A B : G} (hA : A ∈ simples S Δ)
    (hB : B ∈ simples S Δ) :
    IsLeftWeighted S Δ A B ↔ IsHead (Submonoid.closure S) Δ (A * B) A :=
  ⟨fun hw => ⟨hA, prefix_mul_right A hB.1, fun s hs hp => hw.2.2 s hs hp⟩,
    fun hhead => ⟨hA, hB, fun s hs hp => hhead.2.2 s hs hp⟩⟩

/-- The form of Birman, Ko and Lee: a pair of simple elements is left-weighted exactly when no
factorisation of its product into two simple elements has a longer first factor. -/
theorem isLeftWeighted_iff_forall_positiveLength_le (h : Hyp S Δ ℓ) {A B : G}
    (hA : A ∈ simples S Δ) (hB : B ∈ simples S Δ) :
    IsLeftWeighted S Δ A B ↔ ∀ A' B' : G, A' ∈ simples S Δ → B' ∈ simples S Δ →
      A' * B' = A * B → positiveLength S A' ≤ positiveLength S A := by
  rw [h.isLeftWeighted_iff hA hB]
  have hg := h.isGarside
  constructor
  · intro hhead A' B' hA' hB' heq
    have hpre : Prefix (Submonoid.closure S) A' A := by
      apply hhead.2.2 A' hA'
      rw [← heq]
      exact prefix_mul_right A' hB'.1
    have hle := hg.len_le_of_prefix hpre
    rw [← h.natCast_positiveLength hA'.1, ← h.natCast_positiveLength hA.1] at hle
    exact_mod_cast hle
  · intro hw
    obtain ⟨H, hH⟩ := hg.exists_isHead (Submonoid.mul_mem _ hA.1 hB.1)
    have hAH : Prefix (Submonoid.closure S) A H := hH.2.2 A hA (prefix_mul_right A hB.1)
    have hC : (A⁻¹ * H)⁻¹ * B ∈ Submonoid.closure S := by
      have e : (A⁻¹ * H)⁻¹ * B = H⁻¹ * (A * B) := by group
      rw [e]
      exact hH.2.1
    have hB' : IsSimple (Submonoid.closure S) Δ ((A⁻¹ * H)⁻¹ * B) := by
      apply hg.isSimple_of_mul hAH hC
      have e : A⁻¹ * H * ((A⁻¹ * H)⁻¹ * B) = B := by group
      rw [e]
      exact hB
    have hle := hw H ((A⁻¹ * H)⁻¹ * B) hH.1 hB' (by group)
    have hle' : ℓ H ≤ ℓ A := by
      rw [← h.natCast_positiveLength hH.1.1, ← h.natCast_positiveLength hA.1]
      exact_mod_cast hle
    have hAH' : A = H := hg.eq_of_prefix_of_len_le hAH hle'
    rw [← hAH'] at hH
    exact hH

/-- The left-canonical forms are the greedy normal forms: `(u, l)` is a left-canonical form of
`W` exactly when `l` is a greedy list without the factor `Δ` and `W = Δ ^ u * l.prod`. -/
theorem isLeftCanonicalForm_iff (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {l : List G} :
    IsLeftCanonicalForm S Δ W u l ↔
      IsGreedy (Submonoid.closure S) Δ l ∧ (∀ A ∈ l, A ≠ Δ) ∧ W = Δ ^ u * l.prod := by
  constructor
  · rintro ⟨hl, hchain, hW⟩
    refine ⟨⟨fun A hA => ⟨(hl A hA).1, (hl A hA).2.1⟩, ?_⟩, fun A hA => (hl A hA).2.2, hW⟩
    exact (List.IsChain.iff_of_mem_imp fun a b ha hb =>
      h.isLeftWeighted_iff (hl a ha).1 (hl b hb).1).1 hchain
  · rintro ⟨hl, hΔ, hW⟩
    refine ⟨fun A hA => ⟨(hl.1 A hA).1, (hl.1 A hA).2, hΔ A hA⟩, ?_, hW⟩
    exact (List.IsChain.iff_of_mem_imp fun a b ha hb =>
      h.isLeftWeighted_iff (hl.1 a ha).1 (hl.1 b hb).1).2 hl.2

/-- **Existence and uniqueness of the left-canonical form.** -/
theorem existsUnique_isLeftCanonicalForm (h : Hyp S Δ ℓ) (W : G) :
    ∃! p : ℤ × List G, IsLeftCanonicalForm S Δ W p.1 p.2 := by
  have hg := h.isGarside
  obtain ⟨u, l, hl, hΔ, hW⟩ := hg.exists_normal_form W
  refine ⟨(u, l), h.isLeftCanonicalForm_iff.2 ⟨hl, hΔ, hW⟩, ?_⟩
  rintro ⟨u', l'⟩ hp
  obtain ⟨hl', hΔ', hW'⟩ := h.isLeftCanonicalForm_iff.1 hp
  obtain ⟨rfl, rfl⟩ := hg.normal_form_unique hl' hΔ' hl hΔ (hW'.symm.trans hW)
  rfl

/-- The infimum of an element is the exponent of `Δ` in its left-canonical form. -/
theorem inf_eq_of_isLeftCanonicalForm (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {l : List G}
    (hW : IsLeftCanonicalForm S Δ W u l) : inf S Δ W = u := by
  obtain ⟨hl, hΔ, rfl⟩ := h.isLeftCanonicalForm_iff.1 hW
  have key : ∀ r : ℤ, r ≤ inf S Δ (Δ ^ u * l.prod) ↔ r ≤ u := fun r =>
    h.le_inf_iff.trans (h.isGarside.zpow_prefix_normal_form_iff hl hΔ r u)
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-- The supremum of an element is the exponent of `Δ` in its left-canonical form plus the
number of factors. -/
theorem sup_eq_of_isLeftCanonicalForm (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {l : List G}
    (hW : IsLeftCanonicalForm S Δ W u l) : sup S Δ W = u + l.length := by
  obtain ⟨hl, -, rfl⟩ := h.isLeftCanonicalForm_iff.1 hW
  have key : ∀ s : ℤ, sup S Δ (Δ ^ u * l.prod) ≤ s ↔ u + l.length ≤ s := fun s =>
    h.sup_le_iff.trans (h.isGarside.normal_form_prefix_zpow_iff hl u s)
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- The canonical length of an element is the number of factors of its left-canonical form. -/
theorem canonicalLength_eq_of_isLeftCanonicalForm (h : Hyp S Δ ℓ) {W : G} {u : ℤ}
    {l : List G} (hW : IsLeftCanonicalForm S Δ W u l) : canonicalLength S Δ W = l.length := by
  have hinf := h.inf_eq_of_isLeftCanonicalForm hW
  obtain ⟨hl, -, hWeq⟩ := h.isLeftCanonicalForm_iff.1 hW
  have hmem : l.length ∈ {s : ℕ | ∃ l' : List G, l'.length = s ∧
      (∀ A ∈ l', A ∈ simples S Δ) ∧ W = Δ ^ u * l'.prod} := ⟨l, rfl, hl.isSimple, hWeq⟩
  rw [canonicalLength, hinf]
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨l', rfl, hl', hW'⟩
  exact h.isGarside.isGreedy_length_le hl hl' (mul_left_cancel (hWeq.symm.trans hW'))

/-- The canonical length is the difference of the supremum and the infimum. -/
theorem canonicalLength_eq_sup_sub_inf (h : Hyp S Δ ℓ) (W : G) :
    (canonicalLength S Δ W : ℤ) = sup S Δ W - inf S Δ W := by
  obtain ⟨⟨u, l⟩, hW, -⟩ := h.existsUnique_isLeftCanonicalForm W
  rw [h.canonicalLength_eq_of_isLeftCanonicalForm hW, h.sup_eq_of_isLeftCanonicalForm hW,
    h.inf_eq_of_isLeftCanonicalForm hW]
  ring

/-- There are finitely many simple elements. -/
theorem finite_simples (h : Hyp S Δ ℓ) : (simples S Δ).Finite := by
  refine (h.finite_between 0 1).subset fun A hA => ?_
  simpa [simples] using hA

end Hyp

end Summit

end CatLib.Garside
