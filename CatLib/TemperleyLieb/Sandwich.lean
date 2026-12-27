/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/NegligibleIdeal, Lemmas/TemperleyLieb/Sandwich.
-/
module

public import CatLib.TemperleyLieb.Projectors
public import CatLib.TemperleyLieb.CapSpan
public import CatLib.TemperleyLieb.MarkovTrace
public import CatLib.TemperleyLieb.Algebra
public import CatLib.TemperleyLieb.TensorIdeal
public import CatLib.TemperleyLieb.JonesWenzl
public import CatLib.TemperleyLieb.Monoidal
public import Mathlib.CategoryTheory.EqToHom

@[expose] public section

/-!
# Negligible morphisms lie in every ideal that contains the first negligible Jones–Wenzl element

This file reads the formal arguments of `CatLib.TemperleyLieb.Projectors` in the
Temperley–Lieb category.

* `strandRight`: adding a vertical strand on the right of a morphism, with its compatibility
  with identities and composition.
* `id_mem_span_of_wenzl`: for a family given by Wenzl's recursion and a family `J` of subspaces
  closed under composition and adding a strand that contains `f s`, the identity of every object
  is, modulo `J`, a sum of morphisms that factor through some `f j` with `j < s`.
* `mem_of_isNegligible_of_wenzl`, `mem_of_isNegligible_of_jonesWenzl_mem`: if moreover the
  `f j` with `j < s` are annihilated by the generators and have nonzero Markov trace, then every
  negligible morphism lies in `J`.
* `TensorIdeal.mem_of_isNegligible`: a tensor ideal that contains the Jones–Wenzl element on `s`
  strands contains every negligible morphism, when the Chebyshev values `Δ 0, …, Δ (s - 1)` and
  the traces of the Jones–Wenzl elements on fewer than `s` strands are not zero.
-/

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

section Field

variable {K : Type u} [Field K] {δ : K}

/-- **Negligible morphisms lie in every ideal that contains the first negligible idempotent.**
Let `J` be a family of subspaces of the morphism spaces of the Temperley–Lieb category over a
field that is closed under composition on both sides, and let `f j` (`j < s`) be endomorphisms
of the objects `j` that every generator annihilates on both sides and whose Markov trace is not
zero. If the identities of `m` and `n` are, modulo `J`, sums of morphisms that factor through
some `f j` with `j < s`, then every negligible morphism from `m` to `n` lies in `J`. -/
theorem mem_of_isNegligible_of_id_mem_span
    (J : ∀ a b : ℕ, Submodule K (TLCat.obj K δ a ⟶ TLCat.obj K δ b))
    (hJl : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), x ∈ J a b → x ≫ y ∈ J a c)
    (hJr : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), y ∈ J b c → x ≫ y ∈ J a c)
    (f : ∀ j : ℕ, TLCat.obj K δ j ⟶ TLCat.obj K δ j) (s : ℕ) (hδ : 3 ≤ s → δ ≠ 0)
    (hkill : ∀ j, j < s → ∀ (i : ℕ) (hi : i + 1 < j),
      f j ≫ (TL.gen K δ i hi).asHom = 0 ∧ (TL.gen K δ i hi).asHom ≫ f j = 0)
    (htr : ∀ j, j < s → markovTrace K δ j (f j) ≠ 0)
    {m n : ℕ}
    (hm : 𝟙 (TLCat.obj K δ m) ∈
      ThroughIdempotents.span (TLCat.obj K δ) (fun a b => (J a b).toAddSubgroup) f s m)
    (hn : 𝟙 (TLCat.obj K δ n) ∈
      ThroughIdempotents.span (TLCat.obj K δ) (fun a b => (J a b).toAddSubgroup) f s n)
    (x : TLCat.obj K δ m ⟶ TLCat.obj K δ n) (hx : IsNegligible K δ x) : x ∈ J m n := by
  have hunit : ∀ j, j < s → 2 ≤ j → IsUnit δ := fun j hj h2 =>
    (hδ (by omega)).isUnit
  have hkl : ∀ j, j < s → ∀ (a : ℕ) (h : a + 1 < j),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : K)) (f j) = 0 := by
    intro j hj a h
    have := (hkill j hj a h).2
    rw [TL.gen_eq, TL.basis_apply] at this
    exact this
  have hkr : ∀ j, j < s → ∀ (a : ℕ) (h : a + 1 < j),
      compose δ (f j) (Finsupp.single (Diagram.cupCap a h) (1 : K)) = 0 := by
    intro j hj a h
    have := (hkill j hj a h).1
    rw [TL.gen_eq, TL.basis_apply] at this
    exact this
  refine ThroughIdempotents.mem_of_negligible (o := TLCat.obj K δ)
    (J := fun a b => (J a b).toAddSubgroup) (fun x y hx => hJl x y hx) (fun x y hy => hJr x y hy)
    (fun j => markovTrace K δ j) (fun x y => markovTrace_comp_comm x y) ?_ ?_ htr hm hn x
    ((isNegligible_iff_comp x).mp hx)
  · intro i j hi hj hij y
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have h0 : y ≫ f j = 0 := compose_eq_zero_of_lt (hunit j hj) h (f j) (hkl j hj) y
      rw [h0, Limits.comp_zero]
    · have h0 : f i ≫ y = 0 := compose_eq_zero_of_lt' (hunit i hi) h (f i) (hkr i hi) y
      rw [← Category.assoc, h0, Limits.zero_comp]
  · intro i hi y
    have key : ∀ z : Diagram i i →₀ K, ∃ c : K, compose δ z (f i) = c • f i := fun z =>
      ⟨z (Diagram.id i), compose_eq_smul_of_forall_gen' (hunit i hi) (f i) (hkl i hi) z⟩
    obtain ⟨c₁, h1⟩ := key y
    obtain ⟨c₂, h2⟩ := key (f i)
    have h1' : y ≫ f i = c₁ • f i := h1
    have h2' : f i ≫ f i = c₂ • f i := h2
    exact ⟨c₁ * c₂, by rw [h1', Linear.comp_smul, h2', smul_smul]⟩

/-- **Negligible morphisms and Wenzl's recursion.** Let `J` be a family of subspaces of the
morphism spaces of the Temperley–Lieb category over a field, closed under composition on both
sides and under adding a strand on the right. Let `f j` be given by Wenzl's recursion, and
suppose that for `j < s` every generator annihilates `f j` on both sides and the Markov trace of
`f j` is not zero. If `f s` lies in `J`, then every negligible morphism lies in `J`. -/
theorem mem_of_isNegligible_of_wenzl
    (J : ∀ a b : ℕ, Submodule K (TLCat.obj K δ a ⟶ TLCat.obj K δ b))
    (hJl : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), x ∈ J a b → x ≫ y ∈ J a c)
    (hJr : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), y ∈ J b c → x ≫ y ∈ J a c)
    (hJs : ∀ {a b : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b),
      x ∈ J a b → strandRight δ a b x ∈ J (a + 1) (b + 1))
    (f : ∀ j : ℕ, TLCat.obj K δ j ⟶ TLCat.obj K δ j) (c : ℕ → K)
    (hf0 : f 0 = 𝟙 (TLCat.obj K δ 0)) (hf1 : f 1 = 𝟙 (TLCat.obj K δ 1))
    (hrec : ∀ j, End.of (f (j + 2)) = TL.addStrand K δ (j + 1) (End.of (f (j + 1))) -
      c j • (TL.addStrand K δ (j + 1) (End.of (f (j + 1))) * TL.gen K δ j (Nat.lt_succ_self (j + 1)) *
        TL.addStrand K δ (j + 1) (End.of (f (j + 1)))))
    (s : ℕ) (hδ : 3 ≤ s → δ ≠ 0)
    (hkill : ∀ j, j < s → ∀ (i : ℕ) (hi : i + 1 < j),
      f j ≫ (TL.gen K δ i hi).asHom = 0 ∧ (TL.gen K δ i hi).asHom ≫ f j = 0)
    (htr : ∀ j, j < s → markovTrace K δ j (f j) ≠ 0) (hs : f s ∈ J s s)
    {m n : ℕ} (x : TLCat.obj K δ m ⟶ TLCat.obj K δ n) (hx : IsNegligible K δ x) : x ∈ J m n :=
  mem_of_isNegligible_of_id_mem_span J hJl hJr f s hδ hkill htr
    (id_mem_span_of_wenzl J hJl hJr hJs f c hf0 hf1 hrec s m fun _ => hs)
    (id_mem_span_of_wenzl J hJl hJr hJs f c hf0 hf1 hrec s n fun _ => hs) x hx

/-- **Negligible morphisms and the Jones–Wenzl elements.** Let `J` be a family of subspaces of
the morphism spaces of the Temperley–Lieb category over a field, closed under composition on
both sides and under adding a strand on the right. Suppose that the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and that the Jones–Wenzl elements on fewer
than `s` strands have nonzero Markov trace. If the Jones–Wenzl element on `s` strands lies in
`J`, then every negligible morphism lies in `J`. -/
theorem mem_of_isNegligible_of_jonesWenzl_mem
    (J : ∀ a b : ℕ, Submodule K (TLCat.obj K δ a ⟶ TLCat.obj K δ b))
    (hJl : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), x ∈ J a b → x ≫ y ∈ J a c)
    (hJr : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), y ∈ J b c → x ≫ y ∈ J a c)
    (hJs : ∀ {a b : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b),
      x ∈ J a b → strandRight δ a b x ∈ J (a + 1) (b + 1))
    (s : ℕ) (hΔ : ∀ j : ℕ, j < s → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (htr : ∀ j, j < s → markovTrace K δ j (jonesWenzl K δ j).asHom ≠ 0)
    (hs : (jonesWenzl K δ s).asHom ∈ J s s)
    {m n : ℕ} (x : TLCat.obj K δ m ⟶ TLCat.obj K δ n) (hx : IsNegligible K δ x) : x ∈ J m n := by
  have hunit : ∀ j, j < s → ∀ i : ℕ, i < j → IsUnit ((Polynomial.Chebyshev.S K i).eval δ) :=
    fun j hj i hi => (hΔ i (hi.trans hj)).isUnit
  refine mem_of_isNegligible_of_wenzl J hJl hJr hJs (fun j => (jonesWenzl K δ j).asHom)
    (fun j : ℕ => (Polynomial.Chebyshev.S K j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S K (j + 1)).eval δ)) rfl rfl (fun _ => rfl) s
    (fun h3 => ?_) (fun j hj i hi => ?_) htr hs x hx
  · have h := hΔ 1 (by omega)
    rwa [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X] at h
  · exact ⟨congrArg End.asHom (gen_mul_jonesWenzl (hunit j hj) i hi),
      congrArg End.asHom (jonesWenzl_mul_gen (hunit j hj) i hi)⟩

/-- **A tensor ideal that contains the first negligible Jones–Wenzl element contains every
negligible morphism.** Suppose that the Chebyshev values `Δ 0, …, Δ (s - 1)` at the loop value
are not zero and that the Jones–Wenzl elements on fewer than `s` strands have nonzero Markov
trace. Then every tensor ideal of the Temperley–Lieb category that contains the Jones–Wenzl
element on `s` strands contains all negligible morphisms. -/
theorem TensorIdeal.mem_of_isNegligible (I : TensorIdeal K δ) (s : ℕ)
    (hΔ : ∀ j : ℕ, j < s → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (htr : ∀ j, j < s → markovTrace K δ j (jonesWenzl K δ j).asHom ≠ 0)
    (hs : (jonesWenzl K δ s).asHom ∈ I.hom (TLCat.obj K δ s) (TLCat.obj K δ s))
    {a b : TLCat K δ} (x : a ⟶ b) (hx : IsNegligible K δ x) : x ∈ I.hom a b :=
  mem_of_isNegligible_of_jonesWenzl_mem (fun a b => I.hom (TLCat.obj K δ a) (TLCat.obj K δ b))
    (fun _ y hx => I.comp_mem_right y hx) (fun x _ hy => I.comp_mem_left x hy)
    (fun _ hx => I.tensor_mem_right (𝟙 (TLCat.obj K δ 1)) hx) s hΔ htr hs x hx

end Field

end CatLib.TemperleyLieb

/-!
# Sandwiches of an element of a Temperley–Lieb algebra

For an element `g` of the Temperley–Lieb algebra on `n` strands, the sandwiches of `g` are the
morphisms `v ≫ (𝟙 l ⊗ g ⊗ 𝟙 r) ≫ u` (`CatLib.TemperleyLieb.TensorIdeal.sandwiches`). This file shows
that `g` is one of its sandwiches, that sandwiches are closed under composition, scalar
multiplication and adding a strand on the right, that they lie in every tensor ideal that
contains `g`, that they are closed under juxtaposition with arbitrary morphisms on either side
and span the tensor ideal generated by `g` (`TensorIdeal.generatedBy_hom_eq_span_sandwiches`),
and, over a field, that every negligible morphism is a finite sum of sandwiches of the first
negligible Jones–Wenzl element (`TensorIdeal.mem_closure_sandwiches_of_isNegligible`).
-/

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

namespace TensorIdeal

/-- Conjugating the middle factor of a composite by an isomorphism. -/
theorem comp_conj_comp {C : Type*} [Category C] {A B B' D : C} (tv : A ⟶ B) (tG : B ⟶ B)
    (tu : B ⟶ D) (a : B ≅ B') (M : B' ⟶ B') (h : tG ≫ a.hom = a.hom ≫ M) :
    tv ≫ tG ≫ tu = (tv ≫ a.hom) ≫ M ≫ a.inv ≫ tu := by
  have e : tG = a.hom ≫ M ≫ a.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  simp only [Category.assoc]

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- An endomorphism that agrees with `g` up to an identification of the objects is `g`
conjugated by the identification. -/
theorem eq_eqToHom_comp_of_heq {n' : ℕ} (h : n' = n)
    (X : TLCat.obj k δ n' ⟶ TLCat.obj k δ n') (g : TLCat.obj k δ n ⟶ TLCat.obj k δ n)
    (hX : HEq X g) :
    g = eqToHom (congrArg (TLCat.obj k δ) h.symm) ≫ X ≫ eqToHom (congrArg (TLCat.obj k δ) h) := by
  subst h
  rw [eq_of_heq hX, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- An element of a Temperley–Lieb algebra is itself one of its sandwiches, with no strand added
on either side. -/
theorem self_mem_sandwiches (g : TL k δ n) :
    g.asHom ∈ sandwiches g (TLCat.obj k δ n) (TLCat.obj k δ n) := by
  refine ⟨0, 0, eqToHom (congrArg (TLCat.obj k δ) (Nat.zero_add n).symm),
    eqToHom (congrArg (TLCat.obj k δ) (Nat.zero_add n)), ?_⟩
  have h1 : tensorHom (tensorHom (𝟙 (TLCat.obj k δ 0)) g.asHom)
      (𝟙 (TLCat.obj k δ 0)) = tensorHom (𝟙 (TLCat.obj k δ 0)) g.asHom :=
    tensorLin_id_zero _
  rw [h1]
  exact eq_eqToHom_comp_of_heq (Nat.zero_add n) _ g.asHom (tensorLin_id_zero_left_heq g.asHom)

variable (g : TL k δ n)

/-- A sandwich preceded by any morphism is a sandwich. -/
theorem sandwiches_comp_left {a b c : TLCat k δ} (y : a ⟶ b) {x : b ⟶ c}
    (hx : x ∈ sandwiches g b c) : y ≫ x ∈ sandwiches g a c := by
  obtain ⟨l, r, v, u, rfl⟩ := hx
  exact ⟨l, r, y ≫ v, u, by simp only [Category.assoc]⟩

/-- A sandwich followed by any morphism is a sandwich. -/
theorem sandwiches_comp_right {a b c : TLCat k δ} {x : a ⟶ b} (hx : x ∈ sandwiches g a b)
    (y : b ⟶ c) : x ≫ y ∈ sandwiches g a c := by
  obtain ⟨l, r, v, u, rfl⟩ := hx
  exact ⟨l, r, v, u ≫ y, by simp only [Category.assoc]⟩

/-- A scalar multiple of a sandwich is a sandwich. -/
theorem sandwiches_smul {a b : TLCat k δ} (t : k) {x : a ⟶ b} (hx : x ∈ sandwiches g a b) :
    t • x ∈ sandwiches g a b := by
  obtain ⟨l, r, v, u, rfl⟩ := hx
  exact ⟨l, r, t • v, u, by rw [Linear.smul_comp]⟩

/-- A sandwich with a strand added on its right is a sandwich. -/
theorem strandRight_mem_sandwiches {a b : ℕ} {x : TLCat.obj k δ a ⟶ TLCat.obj k δ b}
    (hx : x ∈ sandwiches g (TLCat.obj k δ a) (TLCat.obj k δ b)) :
    strandRight δ a b x ∈ sandwiches g (TLCat.obj k δ (a + 1)) (TLCat.obj k δ (b + 1)) := by
  obtain ⟨l, r, v, u, rfl⟩ := hx
  refine ⟨l, r + 1, strandRight δ a (l + n + r) v, strandRight δ (l + n + r) b u, ?_⟩
  rw [strandRight_comp, strandRight_comp]
  have h : strandRight δ (l + n + r) (l + n + r)
      (tensorHom (tensorHom (𝟙 (TLCat.obj k δ l)) g.asHom)
        (𝟙 (TLCat.obj k δ r))) =
      tensorHom (tensorHom (𝟙 (TLCat.obj k δ l)) g.asHom)
        (𝟙 (TLCat.obj k δ (r + 1))) :=
    (tensorLin_tensorLin_one _ _ _).trans (congrArg _ (tensorLin_id_id r 1))
  rw [h]

/-- The additive monoid generated by the sandwiches is the linear span of the sandwiches. -/
theorem closure_sandwiches (a b : TLCat k δ) :
    AddSubmonoid.closure (sandwiches g a b) =
      (Submodule.span k (sandwiches g a b)).toAddSubmonoid := by
  rw [Submodule.span_eq_closure]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨1, Set.mem_univ _, x, hx, one_smul _ _⟩
  · rintro ⟨t, -, y, hy, rfl⟩
    exact sandwiches_smul g t hy

/-- The span of the sandwiches is closed under composition on the right. -/
theorem comp_mem_span_sandwiches {a b c : TLCat k δ} {x : a ⟶ b}
    (hx : x ∈ Submodule.span k (sandwiches g a b)) (y : b ⟶ c) :
    x ≫ y ∈ Submodule.span k (sandwiches g a c) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (sandwiches_comp_right g hx y)
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add x x' _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | smul t x _ h => rw [Linear.smul_comp]; exact Submodule.smul_mem _ t h

/-- The span of the sandwiches is closed under composition on the left. -/
theorem comp_mem_span_sandwiches' {a b c : TLCat k δ} (y : a ⟶ b) {x : b ⟶ c}
    (hx : x ∈ Submodule.span k (sandwiches g b c)) :
    y ≫ x ∈ Submodule.span k (sandwiches g a c) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (sandwiches_comp_left g y hx)
  | zero => rw [Limits.comp_zero]; exact zero_mem _
  | add x x' _ _ h h' => rw [Preadditive.comp_add]; exact add_mem h h'
  | smul t x _ h => rw [Linear.comp_smul]; exact Submodule.smul_mem _ t h

/-- The span of the sandwiches is closed under adding a strand on the right. -/
theorem strandRight_mem_span_sandwiches {a b : ℕ} {x : TLCat.obj k δ a ⟶ TLCat.obj k δ b}
    (hx : x ∈ Submodule.span k (sandwiches g (TLCat.obj k δ a) (TLCat.obj k δ b))) :
    strandRight δ a b x ∈
      Submodule.span k (sandwiches g (TLCat.obj k δ (a + 1)) (TLCat.obj k δ (b + 1))) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (strandRight_mem_sandwiches g hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x x' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul t x _ h => rw [map_smul]; exact Submodule.smul_mem _ t h

/-- Every sandwich of `g` lies in every tensor ideal that contains `g`. -/
theorem sandwiches_subset (I : TensorIdeal k δ)
    (hg : g.asHom ∈ I.hom (TLCat.obj k δ n) (TLCat.obj k δ n)) (a b : TLCat k δ) :
    sandwiches g a b ⊆ I.hom a b := by
  rintro _ ⟨l, r, v, u, rfl⟩
  exact I.comp_mem_left v (I.comp_mem_right u (I.tensor_mem_right _ (I.tensor_mem_left _ hg)))

/-- A morphism lies in the tensor ideal generated by `g` exactly when it lies in every tensor
ideal that contains `g`. -/
theorem mem_generatedBy_iff {a b : TLCat k δ} (x : a ⟶ b) :
    x ∈ (generatedBy g).hom a b ↔
      ∀ I : TensorIdeal k δ, g.asHom ∈ I.hom (TLCat.obj k δ n) (TLCat.obj k δ n) → x ∈ I.hom a b := by
  change x ∈ ⨅ I ∈ {I : TensorIdeal k δ | g.asHom ∈ I.hom (TLCat.obj k δ n) (TLCat.obj k δ n)},
    I.hom a b ↔ _
  simp only [Submodule.mem_iInf]
  rfl

/-- An element of a Temperley–Lieb algebra lies in the tensor ideal that it generates. -/
theorem self_mem_generatedBy :
    g.asHom ∈ (generatedBy g).hom (TLCat.obj k δ n) (TLCat.obj k δ n) :=
  (mem_generatedBy_iff g (a := TLCat.obj k δ n) (b := TLCat.obj k δ n) g.asHom).mpr fun _ hI => hI

/-- The tensor ideal generated by `g` is contained in every tensor ideal that contains `g`. -/
theorem generatedBy_le (I : TensorIdeal k δ)
    (hg : g.asHom ∈ I.hom (TLCat.obj k δ n) (TLCat.obj k δ n)) : generatedBy g ≤ I :=
  sInf_le hg

/-- The sums of sandwiches of `g` lie in the tensor ideal generated by `g`. -/
theorem closure_sandwiches_le (a b : TLCat k δ) :
    AddSubmonoid.closure (sandwiches g a b) ≤ ((generatedBy g).hom a b).toAddSubmonoid :=
  (AddSubmonoid.closure_le).mpr (sandwiches_subset g _ (self_mem_generatedBy g) a b)

section Juxtaposition

open MonoidalCategory

/-- A sandwich with any morphism placed on its right is a sandwich: the strands of the identity
on the right are added to those on the right of the element. -/
theorem tensorHom_right_mem_sandwiches {m p m' p' : ℕ} {x : TLCat.obj k δ m ⟶ TLCat.obj k δ p}
    (hx : x ∈ sandwiches g (TLCat.obj k δ m) (TLCat.obj k δ p))
    (w : TLCat.obj k δ m' ⟶ TLCat.obj k δ p') :
    tensorHom x w ∈ sandwiches g (TLCat.obj k δ (m + m')) (TLCat.obj k δ (p + p')) := by
  obtain ⟨l, r, v, u, rfl⟩ := hx
  refine ⟨l, r + m',
    tensorHom v (𝟙 (TLCat.obj k δ m')) ≫
      (α_ (TLCat.obj k δ (l + n)) (TLCat.obj k δ r) (TLCat.obj k δ m')).hom,
    (α_ (TLCat.obj k δ (l + n)) (TLCat.obj k δ r) (TLCat.obj k δ m')).inv ≫ tensorHom u w, ?_⟩
  have h := MonoidalCategory.associator_naturality
    (tensorHom (𝟙 (TLCat.obj k δ l)) g.asHom)
    (𝟙 (TLCat.obj k δ r)) (𝟙 (TLCat.obj k δ m'))
  rw [TLCat.id_tensorHom_id] at h
  have e1 : tensorHom (v ≫ tensorHom (tensorHom (𝟙 (TLCat.obj k δ l))
        g.asHom) (𝟙 (TLCat.obj k δ r)) ≫ u) w =
      tensorHom v (𝟙 (TLCat.obj k δ m')) ≫
        tensorHom (tensorHom (tensorHom (𝟙 (TLCat.obj k δ l))
          g.asHom) (𝟙 (TLCat.obj k δ r)))
          (𝟙 (TLCat.obj k δ m')) ≫ tensorHom u w := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
  exact e1.trans (comp_conj_comp _ _ _ _ _ h)

/-- A sandwich with any morphism placed on its left is a sandwich: the strands of the identity
on the left are added to those on the left of the element. -/
theorem tensorHom_left_mem_sandwiches {m p m' p' : ℕ} (w : TLCat.obj k δ m' ⟶ TLCat.obj k δ p')
    {x : TLCat.obj k δ m ⟶ TLCat.obj k δ p}
    (hx : x ∈ sandwiches g (TLCat.obj k δ m) (TLCat.obj k δ p)) :
    tensorHom w x ∈ sandwiches g (TLCat.obj k δ (m' + m)) (TLCat.obj k δ (p' + p)) := by
  obtain ⟨l, r, v, u, rfl⟩ := hx
  -- the identification of `m' + (l + n + r)` with `m' + l + n + r`, in two steps
  let a₁ : TLCat.obj k δ (m' + (l + n + r)) ≅ TLCat.obj k δ (m' + (l + n) + r) :=
    (α_ (TLCat.obj k δ m') (TLCat.obj k δ (l + n)) (TLCat.obj k δ r)).symm
  let a₂ : TLCat.obj k δ (m' + (l + n)) ≅ TLCat.obj k δ (m' + l + n) :=
    (α_ (TLCat.obj k δ m') (TLCat.obj k δ l) (TLCat.obj k δ n)).symm
  let a₃ : TLCat.obj k δ (m' + (l + n) + r) ≅ TLCat.obj k δ (m' + l + n + r) :=
    a₂ ⊗ᵢ Iso.refl (TLCat.obj k δ r)
  refine ⟨m' + l, r, tensorHom (𝟙 (TLCat.obj k δ m')) v ≫ (a₁ ≪≫ a₃).hom,
    (a₁ ≪≫ a₃).inv ≫ tensorHom w u, ?_⟩
  have h1 : tensorHom (𝟙 (TLCat.obj k δ m')) (tensorHom (tensorHom (𝟙 (TLCat.obj k δ l))
        g.asHom) (𝟙 (TLCat.obj k δ r))) ≫ a₁.hom =
      a₁.hom ≫ tensorHom (tensorHom (𝟙 (TLCat.obj k δ m')) (tensorHom (𝟙 (TLCat.obj k δ l))
        g.asHom)) (𝟙 (TLCat.obj k δ r)) :=
    MonoidalCategory.associator_inv_naturality (𝟙 (TLCat.obj k δ m'))
      (tensorHom (𝟙 (TLCat.obj k δ l)) g.asHom)
      (𝟙 (TLCat.obj k δ r))
  have h2 : tensorHom (𝟙 (TLCat.obj k δ m')) (tensorHom (𝟙 (TLCat.obj k δ l))
        g.asHom) ≫ a₂.hom =
      a₂.hom ≫ tensorHom (𝟙 (TLCat.obj k δ (m' + l))) g.asHom := by
    have := MonoidalCategory.associator_inv_naturality (𝟙 (TLCat.obj k δ m'))
      (𝟙 (TLCat.obj k δ l)) g.asHom
    rw [TLCat.id_tensorHom_id] at this
    exact this
  have h3 : tensorHom (tensorHom (𝟙 (TLCat.obj k δ m')) (tensorHom (𝟙 (TLCat.obj k δ l))
        g.asHom)) (𝟙 (TLCat.obj k δ r)) ≫ a₃.hom =
      a₃.hom ≫ tensorHom (tensorHom (𝟙 (TLCat.obj k δ (m' + l)))
        g.asHom) (𝟙 (TLCat.obj k δ r)) :=
    (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ tensorHom h2 rfl).trans (tensorHom_comp_tensorHom _ _ _ _).symm)
  have h : tensorHom (𝟙 (TLCat.obj k δ m')) (tensorHom (tensorHom (𝟙 (TLCat.obj k δ l))
        g.asHom) (𝟙 (TLCat.obj k δ r))) ≫ (a₁ ≪≫ a₃).hom =
      (a₁ ≪≫ a₃).hom ≫ tensorHom (tensorHom (𝟙 (TLCat.obj k δ (m' + l)))
        g.asHom) (𝟙 (TLCat.obj k δ r)) := by
    rw [Iso.trans_hom, ← Category.assoc, h1, Category.assoc, h3, Category.assoc]
  have e1 : tensorHom w (v ≫ tensorHom (tensorHom (𝟙 (TLCat.obj k δ l))
        g.asHom) (𝟙 (TLCat.obj k δ r)) ≫ u) =
      tensorHom (𝟙 (TLCat.obj k δ m')) v ≫
        tensorHom (𝟙 (TLCat.obj k δ m')) (tensorHom (tensorHom (𝟙 (TLCat.obj k δ l))
          g.asHom) (𝟙 (TLCat.obj k δ r))) ≫ tensorHom w u := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
  exact e1.trans (comp_conj_comp _ _ _ _ _ h)

/-- The span of the sandwiches is closed under placing any morphism on the right. -/
theorem tensorHom_right_mem_span_sandwiches {m p m' p' : ℕ}
    {x : TLCat.obj k δ m ⟶ TLCat.obj k δ p}
    (hx : x ∈ Submodule.span k (sandwiches g (TLCat.obj k δ m) (TLCat.obj k δ p)))
    (w : TLCat.obj k δ m' ⟶ TLCat.obj k δ p') :
    tensorHom x w ∈
      Submodule.span k (sandwiches g (TLCat.obj k δ (m + m')) (TLCat.obj k δ (p + p'))) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (tensorHom_right_mem_sandwiches g hx w)
  | zero => rw [tensorHom_zero_left]; exact zero_mem _
  | add x x' _ _ h h' => rw [tensorHom_add_left]; exact add_mem h h'
  | smul t x _ h => rw [tensorHom_smul_left]; exact Submodule.smul_mem _ t h

/-- The span of the sandwiches is closed under placing any morphism on the left. -/
theorem tensorHom_left_mem_span_sandwiches {m p m' p' : ℕ}
    (w : TLCat.obj k δ m' ⟶ TLCat.obj k δ p') {x : TLCat.obj k δ m ⟶ TLCat.obj k δ p}
    (hx : x ∈ Submodule.span k (sandwiches g (TLCat.obj k δ m) (TLCat.obj k δ p))) :
    tensorHom w x ∈
      Submodule.span k (sandwiches g (TLCat.obj k δ (m' + m)) (TLCat.obj k δ (p' + p))) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (tensorHom_left_mem_sandwiches g w hx)
  | zero => rw [tensorHom_zero_right]; exact zero_mem _
  | add x x' _ _ h h' => rw [tensorHom_add_right]; exact add_mem h h'
  | smul t x _ h => rw [tensorHom_smul_right]; exact Submodule.smul_mem _ t h

/-- **The tensor ideal generated by an element is spanned by its sandwiches.** The morphisms
from `a` to `b` in the tensor ideal generated by `g` are the linear combinations of the
morphisms `v ≫ (𝟙 l ⊗ g ⊗ 𝟙 r) ≫ u`. -/
theorem generatedBy_hom_eq_span_sandwiches (a b : TLCat k δ) :
    (generatedBy g).hom a b = Submodule.span k (sandwiches g a b) := by
  apply le_antisymm
  · let J : TensorIdeal k δ :=
      { hom := fun a b => Submodule.span k (sandwiches g a b)
        comp_mem := fun hx w u => ⟨comp_mem_span_sandwiches' g u hx,
            comp_mem_span_sandwiches g hx w⟩
        tensor_mem := fun hx u =>
          ⟨tensorHom_right_mem_span_sandwiches g hx u, tensorHom_left_mem_span_sandwiches g u hx⟩ }
    exact generatedBy_le g J (Submodule.subset_span (self_mem_sandwiches g)) a b
  · exact Submodule.span_le.2 (sandwiches_subset g _ (self_mem_generatedBy g) a b)

end Juxtaposition

end TensorIdeal

section Field

variable {K : Type u} [Field K] {δ : K}

/-- **Negligible morphisms are sums of sandwiches of the first negligible Jones–Wenzl element.**
Suppose that the Chebyshev values `Δ 0, …, Δ (s - 1)` at the loop value are not zero and that
the Jones–Wenzl elements on fewer than `s` strands have nonzero Markov trace. Then every
negligible morphism of the Temperley–Lieb category is a finite sum of morphisms
`v ≫ (𝟙 l ⊗ f ⊗ 𝟙 r) ≫ u`, where `f` is the Jones–Wenzl element on `s` strands. -/
theorem TensorIdeal.mem_closure_sandwiches_of_isNegligible (s : ℕ)
    (hΔ : ∀ j : ℕ, j < s → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (htr : ∀ j, j < s → markovTrace K δ j (jonesWenzl K δ j).asHom ≠ 0)
    {a b : TLCat K δ} (x : a ⟶ b) (hx : IsNegligible K δ x) :
    x ∈ AddSubmonoid.closure (TensorIdeal.sandwiches (jonesWenzl K δ s) a b) := by
  rw [TensorIdeal.closure_sandwiches]
  exact mem_of_isNegligible_of_jonesWenzl_mem
    (fun a b => Submodule.span K
      (TensorIdeal.sandwiches (jonesWenzl K δ s) (TLCat.obj K δ a) (TLCat.obj K δ b)))
    (fun _ y hx => TensorIdeal.comp_mem_span_sandwiches _ hx y)
    (fun x _ hy => TensorIdeal.comp_mem_span_sandwiches' _ x hy)
    (fun _ hx => TensorIdeal.strandRight_mem_span_sandwiches _ hx) s hΔ htr
    (Submodule.subset_span (TensorIdeal.self_mem_sandwiches _)) x hx

end Field

end CatLib.TemperleyLieb
