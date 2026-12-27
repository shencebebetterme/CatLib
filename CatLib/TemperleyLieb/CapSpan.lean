/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/Turnback, Lemmas/TemperleyLieb/CapSpan, Lemmas/TemperleyLieb/NegligibleIdeal.
-/
module

public import CatLib.TemperleyLieb.Projectors
public import CatLib.TemperleyLieb.Algebra
public import CatLib.TemperleyLieb.Relations
public import CatLib.TemperleyLieb.Standard
public import CatLib.RepresentationTheory.CellCategory

@[expose] public section

/-!
# Turnbacks: diagrams with an arc on one side, and combinations killed by the generators

A diagram with an arc between two bottom points absorbs a generator composed before it, up to
the loop value; likewise on top. Hence a combination `f` of `(n, n)`-diagrams that is killed by
all generators on one side, over a ring in which the loop value is a unit (needed only when
`2 ≤ n`, as otherwise there are no such arcs), kills every diagram that has an arc on that side.
This gives the orthogonality properties of the Jones–Wenzl
idempotents in the Temperley–Lieb category in a form that does not mention them:

* `compose_eq_zero_of_lt`, `compose_eq_zero_of_lt'`: such an `f` kills all morphisms from, or to,
  fewer than `n` points;
* `compose_eq_smul_of_forall_gen'`: composing any combination `x` of `(n, n)`-diagrams with an
  `f` killed by the generators composed before it gives the coefficient of the identity diagram
  in `x` times `f`;
* `Diagram.exists_comp_eq_cupCap`, `exists_compose_eq_single_cupCap`: the last generator on
  `n + 2` strands factors through `n` strands.

Everything is stated for combinations of diagrams and `compose`; on morphisms of the
Temperley–Lieb category the statements apply as they stand, composition there being `compose`.
-/

namespace CatLib.TemperleyLieb

universe u

variable {k : Type u} [CommRing k] {δ : k} {n l : ℕ}

/-- A generator composed with a diagram that has an arc between the bottom points `a`, `a + 1`
gives `δ` times the diagram. -/
theorem compose_cupCap_single_of_bottom_arc (a : ℕ) (h : a + 1 < n) (D : Diagram n l)
    (hD : D.1 (Sum.inl ⟨a, Nat.lt_of_succ_lt h⟩) = Sum.inl ⟨a + 1, h⟩) :
    compose δ (Finsupp.single (Diagram.cupCap a h) (1 : k)) (Finsupp.single D (1 : k)) =
      δ • (Finsupp.single D (1 : k) : Diagram n l →₀ k) := by
  rw [compose_single_single, Diagram.cupCap_comp_of_bottom_arc a h D hD,
    Diagram.cupCap_loops_of_bottom_arc a h D hD]
  simp

/-- A diagram that has an arc between the top points `a`, `a + 1`, composed with a generator,
gives `δ` times the diagram. -/
theorem compose_single_cupCap_of_top_arc (a : ℕ) (h : a + 1 < n) (D : Diagram l n)
    (hD : D.1 (Sum.inr ⟨a, Nat.lt_of_succ_lt h⟩) = Sum.inr ⟨a + 1, h⟩) :
    compose δ (Finsupp.single D (1 : k)) (Finsupp.single (Diagram.cupCap a h) (1 : k)) =
      δ • (Finsupp.single D (1 : k) : Diagram l n →₀ k) := by
  rw [compose_single_single, Diagram.comp_cupCap_of_top_arc a h D hD,
    Diagram.loops_cupCap_of_top_arc a h D hD]
  simp

/-- A combination of `(n, n)`-diagrams killed by the generators composed after it kills every
diagram with an arc between two bottom points. -/
theorem compose_single_eq_zero_of_bottom_arc (hδ : 2 ≤ n → IsUnit δ) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ f (Finsupp.single (Diagram.cupCap a h) (1 : k)) = 0)
    (D : Diagram n l) (hD : ∃ a a', D.1 (Sum.inl a) = Sum.inl a') :
    compose δ f (Finsupp.single D (1 : k)) = 0 := by
  obtain ⟨a, a', haa'⟩ := hD
  obtain ⟨i, hi, hfi⟩ := D.2.exists_inl_succ haa'
  obtain ⟨c, hc⟩ := (hδ (by omega)).exists_left_inv
  have h1 := compose_cupCap_single_of_bottom_arc (k := k) (δ := δ) i hi D hfi
  have h2 : (Finsupp.single D (1 : k) : Diagram n l →₀ k) =
      c • compose δ (Finsupp.single (Diagram.cupCap i hi) (1 : k)) (Finsupp.single D (1 : k)) := by
    rw [h1, smul_smul, hc, one_smul]
  rw [h2, map_smul, ← compose_assoc, hf, map_zero, LinearMap.zero_apply, smul_zero]

/-- A combination of `(n, n)`-diagrams killed by the generators composed before it kills every
diagram with an arc between two top points. -/
theorem compose_single_eq_zero_of_top_arc (hδ : 2 ≤ n → IsUnit δ) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : k)) f = 0)
    (D : Diagram l n) (hD : ∃ b b', D.1 (Sum.inr b) = Sum.inr b') :
    compose δ (Finsupp.single D (1 : k)) f = 0 := by
  obtain ⟨b, b', hbb'⟩ := hD
  obtain ⟨i, hi, hfi⟩ := D.2.exists_inr_succ hbb'
  obtain ⟨c, hc⟩ := (hδ (by omega)).exists_left_inv
  have h1 := compose_single_cupCap_of_top_arc (k := k) (δ := δ) i hi D hfi
  have h2 : (Finsupp.single D (1 : k) : Diagram l n →₀ k) =
      c • compose δ (Finsupp.single D (1 : k)) (Finsupp.single (Diagram.cupCap i hi) (1 : k)) := by
    rw [h1, smul_smul, hc, one_smul]
  rw [h2, map_smul, LinearMap.smul_apply, compose_assoc, hf, map_zero, smul_zero]

/-- A combination of `(n, n)`-diagrams killed by the generators composed before it kills every
morphism from fewer than `n` points. -/
theorem compose_eq_zero_of_lt (hδ : 2 ≤ n → IsUnit δ) (hl : l < n) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : k)) f = 0)
    (x : Diagram l n →₀ k) : compose δ x f = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | single D r =>
    have h1 : (Finsupp.single D r : Diagram l n →₀ k) = r • Finsupp.single D 1 := by simp
    rw [h1, map_smul, LinearMap.smul_apply,
      compose_single_eq_zero_of_top_arc hδ f hf D (exists_inr_inr_of_lt D.2.1 hl), smul_zero]

/-- A combination of `(n, n)`-diagrams killed by the generators composed after it kills every
morphism to fewer than `n` points. -/
theorem compose_eq_zero_of_lt' (hδ : 2 ≤ n → IsUnit δ) (hl : l < n) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ f (Finsupp.single (Diagram.cupCap a h) (1 : k)) = 0)
    (x : Diagram n l →₀ k) : compose δ f x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | single D r =>
    have h1 : (Finsupp.single D r : Diagram n l →₀ k) = r • Finsupp.single D 1 := by simp
    rw [h1, map_smul,
      compose_single_eq_zero_of_bottom_arc hδ f hf D (exists_inl_inl_of_lt D.2.1 hl), smul_zero]

/-- A diagram on `n` and `n` points other than the identity has an arc between two bottom
points. -/
theorem Diagram.exists_inl_inl_of_ne_id (D : Diagram n n) (hD : D ≠ Diagram.id n) :
    ∃ a a', D.1 (Sum.inl a) = Sum.inl a' := by
  by_contra hcon
  apply hD
  apply Subtype.ext
  exact D.2.eq_idPartner fun a a' h => hcon ⟨a, a', h⟩

/-- A diagram on `n` and `n` points other than the identity has an arc between two top points. -/
theorem Diagram.exists_inr_inr_of_ne_id (D : Diagram n n) (hD : D ≠ Diagram.id n) :
    ∃ b b', D.1 (Sum.inr b) = Sum.inr b' := by
  have h1 : D.flip ≠ Diagram.id n := by
    intro h
    apply hD
    rw [← Diagram.flip_flip D, h, Diagram.flip_id]
  obtain ⟨a, a', h⟩ := Diagram.exists_inl_inl_of_ne_id D.flip h1
  refine ⟨a, a', ?_⟩
  have h2 : flipPartner D.1 (Sum.inl a) = Sum.inl a' := h
  have := congrArg Sum.swap h2
  simpa [flipPartner] using this

/-- A combination `f` of `(n, n)`-diagrams killed by the generators composed before it absorbs
every combination `x` composed before it: the result is the coefficient of the identity diagram
in `x` times `f`. -/
theorem compose_eq_smul_of_forall_gen' (hδ : 2 ≤ n → IsUnit δ) (f : Diagram n n →₀ k)
    (hf : ∀ (a : ℕ) (h : a + 1 < n),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : k)) f = 0)
    (x : Diagram n n →₀ k) : compose δ x f = x (Diagram.id n) • f := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, h₁, h₂, Finsupp.add_apply, add_smul]
  | single D r =>
    have h1 : (Finsupp.single D r : Diagram n n →₀ k) = r • Finsupp.single D 1 := by simp
    by_cases hD : D = Diagram.id n
    · subst hD
      rw [h1, map_smul, LinearMap.smul_apply, compose_id_left, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · rw [h1, map_smul, LinearMap.smul_apply, compose_single_eq_zero_of_top_arc hδ f hf D
        (Diagram.exists_inr_inr_of_ne_id D hD), smul_zero, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hD), smul_zero, zero_smul]

/-- The last generator diagram on `n + 2` strands factors through `n` strands: it is a diagram
with a cap on the last two bottom points, followed by a diagram with a cup on the last two top
points, and no loop is closed. -/
theorem Diagram.exists_comp_eq_cupCap (n : ℕ) :
    ∃ (x : Diagram (n + 2) n) (y : Diagram n (n + 2)),
      x.comp y = Diagram.cupCap n (Nat.lt_succ_self (n + 1)) ∧ x.loops y = 0 := by
  let cap : Diagram 2 0 := ⟨Sum.map Fin.rev _root_.id, by decide⟩
  let cup : Diagram 0 2 := ⟨Sum.map _root_.id Fin.rev, by decide⟩
  have h1 : cap.comp cup = ⟨capCup, by decide⟩ := Subtype.ext (by decide)
  have h2 : cap.loops cup = 0 := by decide
  refine ⟨(Diagram.id n).tensor cap, (Diagram.id n).tensor cup, ?_, ?_⟩
  · rw [Diagram.tensor_comp, Diagram.id_comp, h1]
    apply Subtype.ext
    exact IsCupCapAt.eq (isPairing_tensorPartner (isPairing_idPartner n) isPairing_capCup)
      (isPairing_cupCapPartner n _) (isCupCapAt_capCup.idPartner_tensorPartner n)
      (isCupCapAt_cupCapPartner n _)
  · rw [Diagram.loops_tensor, Diagram.loops_id_left, h2]

/-- The last generator on `n + 2` strands is a composite of two morphisms through `n`
strands. -/
theorem exists_compose_eq_single_cupCap (δ : k) (n : ℕ) :
    ∃ (x : Diagram (n + 2) n →₀ k) (y : Diagram n (n + 2) →₀ k),
      compose δ x y = Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1 := by
  obtain ⟨x, y, hxy, hl⟩ := Diagram.exists_comp_eq_cupCap n
  refine ⟨Finsupp.single x 1, Finsupp.single y 1, ?_⟩
  rw [compose_single_single, hxy, hl]
  simp

end CatLib.TemperleyLieb

/-
The combinations of Temperley–Lieb diagrams that are not monic: they are stable under stacking on
top, they form the submodule that is divided out in the standard modules, and an element that the
generators annihilate on both sides annihilates them. Every pair of sizes `t`, `t + 2 * p` has a
monic diagram.
-/

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {δ : k} {l m n p : ℕ}

namespace Diagram

/-- A diagram is not monic exactly when an arc joins two of its bottom points. -/
theorem not_isMonic_iff (d : Diagram m n) :
    ¬ d.IsMonic ↔ ∃ a a' : Fin m, d.1 (Sum.inl a) = Sum.inl a' := by
  unfold IsMonic
  constructor
  · intro h
    by_contra hcon
    apply h
    intro i
    rcases hi : d.1 (Sum.inl i) with a | j
    · exact (hcon ⟨i, a, hi⟩).elim
    · exact ⟨j, rfl⟩
  · rintro ⟨a, a', h⟩ hm
    obtain ⟨j, hj⟩ := hm a
    rw [h] at hj
    exact Sum.inl_ne_inr hj

/-- Stacking a diagram on top of a diagram that is not monic gives a diagram that is not monic. -/
theorem not_isMonic_comp {a : Diagram l m} (h : ¬ a.IsMonic) (b : Diagram m p) :
    ¬ (a.comp b).IsMonic := by
  rw [not_isMonic_iff] at h ⊢
  obtain ⟨x, x', hx⟩ := h
  exact ⟨x, x', stack_inl_of_inl a.1 b.1 hx⟩

/-- A diagram with more bottom points than top points is not monic. -/
theorem not_isMonic_of_lt (d : Diagram l m) (h : m < l) : ¬ d.IsMonic := by
  rw [not_isMonic_iff]
  exact exists_inl_inl_of_lt d.2.1 h

/-- A monic diagram with as many bottom points as top points is the identity diagram. -/
theorem IsMonic.eq_id {d : Diagram n n} (h : d.IsMonic) : d = Diagram.id n := by
  apply Subtype.ext
  apply d.2.eq_idPartner
  intro a a' ha
  exact (not_isMonic_iff d).2 ⟨a, a', ha⟩ h

/-- The identity diagram is monic. -/
theorem isMonic_id (n : ℕ) : (Diagram.id n).IsMonic := fun i => ⟨i, rfl⟩

end Diagram

/-- The combinations of diagrams that are not monic. -/
noncomputable def capSpan (k : Type u) [CommRing k] (m n : ℕ) : Submodule k (Diagram m n →₀ k) :=
  Finsupp.supported k k {d | ¬ d.IsMonic}

/-- A diagram that is not monic lies in `capSpan`. -/
theorem single_mem_capSpan {d : Diagram m n} (h : ¬ d.IsMonic) (r : k) :
    Finsupp.single d r ∈ capSpan k m n :=
  Finsupp.single_mem_supported k r h

/-- Composing a combination of diagrams that are not monic with anything stacked on top gives a
combination of diagrams that are not monic. -/
theorem compose_mem_capSpan (δ : k) {x : Diagram l m →₀ k} (hx : x ∈ capSpan k l m)
    (y : Diagram m p →₀ k) : compose δ x y ∈ capSpan k l p := by
  have hx' : x ∈ Submodule.span k ((fun d => Finsupp.single d (1 : k)) '' {d | ¬ d.IsMonic}) := by
    rw [← Finsupp.supported_eq_span_single]; exact hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | single e s =>
      rw [compose_single_single]
      exact single_mem_capSpan (Diagram.not_isMonic_comp hd e) _
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x₁ x₂ _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem h₁ h₂
  | smul c x _ h =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ c h

/-- The submodule generated by the diagrams that are not monic, under stacking on top, consists
of the combinations of diagrams that are not monic. -/
theorem mem_capSubmodule_iff (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    x ∈ capSubmodule k δ m n ↔ x ∈ capSpan k m n := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      exact single_mem_capSpan hd 1
    | zero => exact zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul a x _ h => exact compose_mem_capSpan δ h a.asHom
  · intro hx
    have hx' : x ∈ Submodule.span k
        ((fun d => Finsupp.single d (1 : k)) '' {d : Diagram m n | ¬ d.IsMonic}) := by
      rw [← Finsupp.supported_eq_span_single]; exact hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      exact Submodule.subset_span ⟨d, hd, rfl⟩
    | zero => exact zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul c x _ h => exact CatLib.CellCategory.smul_mem (capSubmodule k δ m n) c h

namespace Diagram

/-- Bending `p` bottom points of a monic diagram to the top gives a monic diagram. -/
theorem nonempty_monicDiagram_bend : ∀ (p t n m : ℕ), m = t + p → Nonempty (MonicDiagram m n) →
    ∀ n' : ℕ, n' = n + p → Nonempty (MonicDiagram t n') := by
  intro p
  induction p with
  | zero =>
    intro t n m hm h n' hn'
    obtain rfl : m = t := hm
    obtain rfl : n' = n := hn'
    exact h
  | succ p ih =>
    intro t n m hm h n' hn'
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨t + p, by omega⟩
    obtain ⟨y⟩ := h
    exact ih t (n + 1) m (by omega) ⟨y.bend⟩ n' (by omega)

/-- There is a monic diagram with `t` bottom points and `t + 2 * p` top points. -/
theorem exists_isMonic (t p n : ℕ) (h : t + 2 * p = n) : ∃ d : Diagram t n, d.IsMonic := by
  obtain ⟨d⟩ := nonempty_monicDiagram_bend p t (t + p) (t + p) rfl ⟨MonicDiagram.one (t + p)⟩ n
    (by omega)
  exact ⟨d.1, d.2⟩

end Diagram

section kill

variable {t : ℕ} {f : Diagram t t →₀ k} (hδ : IsUnit δ)
  (hkill : ∀ (i : ℕ) (hi : i + 1 < t),
    compose δ f (Finsupp.single (Diagram.cupCap i hi) 1) = 0 ∧
      compose δ (Finsupp.single (Diagram.cupCap i hi) 1) f = 0)

include hδ hkill

/-- A combination `f` of diagrams that every generator annihilates on both sides annihilates,
from below, every diagram that is not monic. -/
theorem compose_single_eq_zero_of_not_isMonic {d : Diagram t m} (h : ¬ d.IsMonic) (r : k) :
    compose δ f (Finsupp.single d r) = 0 := by
  have h1 : (Finsupp.single d r : Diagram t m →₀ k) = r • Finsupp.single d 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, compose_single_eq_zero_of_bottom_arc (fun _ => hδ) f
    (fun a ha => (hkill a ha).1) d ((Diagram.not_isMonic_iff d).1 h), smul_zero]

/-- Such an `f` annihilates from below every combination of diagrams that are not monic. -/
theorem compose_eq_zero_of_mem_capSpan {x : Diagram t m →₀ k} (hx : x ∈ capSpan k t m) :
    compose δ f x = 0 := by
  have hx' : x ∈ Submodule.span k
      ((fun d => Finsupp.single d (1 : k)) '' {d : Diagram t m | ¬ d.IsMonic}) := by
    rw [← Finsupp.supported_eq_span_single]; exact hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    exact compose_single_eq_zero_of_not_isMonic hδ hkill hd 1
  | zero => rw [map_zero]
  | add x₁ x₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | smul c x _ h => rw [map_smul, h, smul_zero]

end kill

/-- If the coefficient of the identity diagram in `f` is one, then composing with `f` from below
changes a combination of diagrams by a combination of diagrams that are not monic. -/
theorem compose_sub_mem_capSpan (δ : k) {t : ℕ} {f : Diagram t t →₀ k}
    (hone : f (Diagram.id t) = 1) (x : Diagram t n →₀ k) : compose δ f x - x ∈ capSpan k t n := by
  classical
  have h1 : f - Finsupp.single (Diagram.id t) 1 ∈ capSpan k t t := by
    intro d hd
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.sub_apply] at hd
    intro hm
    apply hd
    rw [hm.eq_id, hone, Finsupp.single_eq_same, sub_self]
  have h2 := compose_mem_capSpan δ h1 x
  rwa [map_sub, LinearMap.sub_apply, compose_id_left] at h2

end CatLib.TemperleyLieb

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

section Ring

variable {k : Type u} [CommRing k] {δ : k}

/-- Adding a vertical strand to the right of a morphism of the Temperley–Lieb category, as a
linear map between morphism spaces. -/
noncomputable def strandRight (δ : k) (a b : ℕ) :
    (TLCat.obj k δ a ⟶ TLCat.obj k δ b) →ₗ[k]
      (TLCat.obj k δ (a + 1) ⟶ TLCat.obj k δ (b + 1)) :=
  (tensorLin (k := k)).flip (Finsupp.single (Diagram.id 1) 1)

/-- Adding a strand to an identity gives an identity. -/
theorem strandRight_id (a : ℕ) :
    strandRight δ a a (𝟙 (TLCat.obj k δ a)) = 𝟙 (TLCat.obj k δ (a + 1)) :=
  tensorLin_id_id a 1

/-- Adding a strand is compatible with composition. -/
theorem strandRight_comp {a b c : ℕ} (x : TLCat.obj k δ a ⟶ TLCat.obj k δ b)
    (y : TLCat.obj k δ b ⟶ TLCat.obj k δ c) :
    strandRight δ a c (x ≫ y) = strandRight δ a b x ≫ strandRight δ b c y := by
  have h := compose_tensorLin δ x y (Finsupp.single (Diagram.id 1) (1 : k))
    (Finsupp.single (Diagram.id 1) (1 : k))
  rw [compose_id_left] at h
  exact h.symm

/-- The last generator of the Temperley–Lieb algebra on `n + 2` strands factors through the
object `n`. -/
theorem exists_comp_eq_gen (δ : k) (n : ℕ) :
    ∃ (x : TLCat.obj k δ (n + 2) ⟶ TLCat.obj k δ n) (y : TLCat.obj k δ n ⟶ TLCat.obj k δ (n + 2)),
      x ≫ y = (TL.gen k δ n (Nat.lt_succ_self (n + 1))).asHom := by
  obtain ⟨x, y, hxy⟩ := exists_compose_eq_single_cupCap δ n
  refine ⟨x, y, ?_⟩
  rw [TL.gen_eq, TL.basis_apply]
  exact hxy

/-- One step of Wenzl's recursion, read in the category: if `g = J - c • (J * e * J)`, where `J`
is `F` with a strand added and `e` is the last generator on `n + 2` strands, then `F` with a
strand added is `g` plus a morphism that factors through the object `n`. -/
theorem exists_strandRight_eq_add_comp (n : ℕ)
    (F : TLCat.obj k δ (n + 1) ⟶ TLCat.obj k δ (n + 1))
    (g : TLCat.obj k δ (n + 2) ⟶ TLCat.obj k δ (n + 2)) (c : k)
    (h : End.of g = TL.addStrand k δ (n + 1) (End.of F) -
      c • (TL.addStrand k δ (n + 1) (End.of F) * TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
        TL.addStrand k δ (n + 1) (End.of F))) :
    ∃ (x : TLCat.obj k δ (n + 2) ⟶ TLCat.obj k δ n)
      (y : TLCat.obj k δ n ⟶ TLCat.obj k δ (n + 2)),
      strandRight δ (n + 1) (n + 1) F = g + x ≫ y := by
  obtain ⟨x, y, hxy⟩ := exists_comp_eq_gen δ n
  refine ⟨c • (strandRight δ (n + 1) (n + 1) F ≫ x), y ≫ strandRight δ (n + 1) (n + 1) F, ?_⟩
  have h1 : (c • (strandRight δ (n + 1) (n + 1) F ≫ x)) ≫ y ≫ strandRight δ (n + 1) (n + 1) F =
      c • (TL.addStrand k δ (n + 1) (End.of F) * TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
        TL.addStrand k δ (n + 1) (End.of F)).asHom := by
    rw [Linear.smul_comp, Category.assoc, ← Category.assoc x, hxy]
    rfl
  rw [h1]
  have e := congrArg End.asHom h
  change g = _ at e
  rw [e]
  exact (sub_add_cancel _ _).symm

/-- **Resolution of the identity in the Temperley–Lieb category, modulo an ideal.** Let `J` be
a family of subspaces of the morphism spaces that is closed under composition on both sides and
under adding a strand on the right, and let `f j` be elements of the Temperley–Lieb algebras
with `f 0 = 1`, `f 1 = 1` that satisfy Wenzl's recursion
`f (j + 2) = F - c j • (F * e * F)`, where `F` is `f (j + 1)` with a strand added and `e` is the
last generator. If `f s` lies in `J` (needed only when `s ≤ n`), then the identity of `n` is,
modulo `J`, a sum of morphisms `u ≫ f j ≫ v` with `j ≤ n` and `j < s`. -/
theorem id_mem_span_of_wenzl
    (J : ∀ a b : ℕ, Submodule k (TLCat.obj k δ a ⟶ TLCat.obj k δ b))
    (hJl : ∀ {a b c : ℕ} (x : TLCat.obj k δ a ⟶ TLCat.obj k δ b)
      (y : TLCat.obj k δ b ⟶ TLCat.obj k δ c), x ∈ J a b → x ≫ y ∈ J a c)
    (hJr : ∀ {a b c : ℕ} (x : TLCat.obj k δ a ⟶ TLCat.obj k δ b)
      (y : TLCat.obj k δ b ⟶ TLCat.obj k δ c), y ∈ J b c → x ≫ y ∈ J a c)
    (hJs : ∀ {a b : ℕ} (x : TLCat.obj k δ a ⟶ TLCat.obj k δ b),
      x ∈ J a b → strandRight δ a b x ∈ J (a + 1) (b + 1))
    (f : ∀ j : ℕ, TLCat.obj k δ j ⟶ TLCat.obj k δ j) (c : ℕ → k)
    (hf0 : f 0 = 𝟙 (TLCat.obj k δ 0)) (hf1 : f 1 = 𝟙 (TLCat.obj k δ 1))
    (hrec : ∀ j, End.of (f (j + 2)) = TL.addStrand k δ (j + 1) (End.of (f (j + 1))) -
      c j • (TL.addStrand k δ (j + 1) (End.of (f (j + 1))) * TL.gen k δ j (Nat.lt_succ_self (j + 1)) *
        TL.addStrand k δ (j + 1) (End.of (f (j + 1)))))
    (s n : ℕ) (hs : s ≤ n → f s ∈ J s s) :
    𝟙 (TLCat.obj k δ n) ∈
      ThroughIdempotents.span (TLCat.obj k δ) (fun a b => (J a b).toAddSubgroup) f s n := by
  refine ThroughIdempotents.id_mem_span (o := TLCat.obj k δ)
    (J := fun a b => (J a b).toAddSubgroup) (fun x y hx => hJl x y hx) (fun x y hy => hJr x y hy)
    (fun a b => (strandRight δ a b).toAddMonoidHom) (fun a => strandRight_id a)
    (fun x y => strandRight_comp x y) (fun x hx => hJs x hx) hf0 (fun _ => ?_) (fun j _ => ?_)
    n hs
  · rw [hf0, hf1]
    exact strandRight_id 0
  · exact exists_strandRight_eq_add_comp j (f (j + 1)) (f (j + 2)) (c j) (hrec j)

end Ring

end CatLib.TemperleyLieb
