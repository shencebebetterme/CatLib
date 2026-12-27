/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/GenericSemisimple, TemperleyLieb/Standard/Proofs.
-/
module

public import CatLib.TemperleyLieb.CapSpan
public import CatLib.TemperleyLieb.Projectors
public import CatLib.TemperleyLieb.Count
public import CatLib.TemperleyLieb.JonesWenzl
public import CatLib.TemperleyLieb.Chebyshev

@[expose] public section

/-
Semisimplicity of the Temperley–Lieb algebra and the classification of its simple modules by
the standard modules, from a family of elements with the properties of the Jones–Wenzl
idempotents: coefficient one at the identity diagram, annihilated by the generators, and related
by Wenzl's recursion.
-/

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

section generic

variable {K : Type u} [Field K] {δ : K} (hδ : δ ≠ 0) (f : ∀ t : ℕ, TL K δ t)
  (hone : ∀ t, TL.eps K δ t (f t) = 1)
  (hkill : ∀ (t i : ℕ) (hi : i + 1 < t), TL.gen K δ i hi * f t = 0 ∧ f t * TL.gen K δ i hi = 0)

include hkill in
/-- The hypotheses on `f t` in terms of composition of combinations of diagrams. -/
theorem compose_cupCap_eq_zero (t i : ℕ) (hi : i + 1 < t) :
    compose δ (f t).asHom (Finsupp.single (Diagram.cupCap i hi) 1) = 0 ∧
      compose δ (Finsupp.single (Diagram.cupCap i hi) 1) (f t).asHom = 0 := by
  have e : (show Diagram t t →₀ K from (TL.gen K δ i hi).asHom) =
      Finsupp.single (Diagram.cupCap i hi) 1 := congrArg End.asHom (TL.basis_apply (δ := δ) _)
  rw [← e]
  exact ⟨congrArg End.asHom (hkill t i hi).1, congrArg End.asHom (hkill t i hi).2⟩

include hδ hkill in
/-- `f t` annihilates the submodule of the combinations of diagrams that are not monic. -/
theorem comp_eq_zero_of_mem_capSubmodule {t n : ℕ} {x : TLCat.obj K δ t ⟶ TLCat.obj K δ n}
    (hx : x ∈ capSubmodule K δ t n) :
    (show TLCat.obj K δ t ⟶ TLCat.obj K δ t from (f t).asHom) ≫ x = 0 :=
  compose_eq_zero_of_mem_capSpan (IsUnit.mk0 δ hδ) (compose_cupCap_eq_zero f hkill t)
    ((mem_capSubmodule_iff x).1 hx)

include hone in
/-- Composing with `f t` changes a morphism by a combination of diagrams that are not monic. -/
theorem comp_sub_mem_capSubmodule {t n : ℕ} (x : TLCat.obj K δ t ⟶ TLCat.obj K δ n) :
    (show TLCat.obj K δ t ⟶ TLCat.obj K δ t from (f t).asHom) ≫ x - x ∈ capSubmodule K δ t n := by
  rw [mem_capSubmodule_iff]
  refine compose_sub_mem_capSpan δ ?_ x
  have h := hone t
  rwa [TL.eps, Module.Basis.coord_apply] at h

include hδ hkill in
/-- Every endomorphism followed by `f t` is a scalar multiple of `f t`. -/
theorem exists_comp_eq_smul {t : ℕ} (b : TLCat.obj K δ t ⟶ TLCat.obj K δ t) :
    ∃ c : K, b ≫ (show TLCat.obj K δ t ⟶ TLCat.obj K δ t from (f t).asHom) =
      c • (show TLCat.obj K δ t ⟶ TLCat.obj K δ t from (f t).asHom) :=
  ⟨_, compose_eq_smul_of_forall_gen' (fun _ => IsUnit.mk0 δ hδ) (f t).asHom
    (fun a ha => (compose_cupCap_eq_zero f hkill t a ha).2) b⟩

include hδ hkill in
/-- A morphism through `f t` from an object with a different number of points lies in the
submodule of the combinations of diagrams that are not monic. -/
theorem comp_comp_mem_capSubmodule {s t n : ℕ} (hst : s ≠ t)
    (w : TLCat.obj K δ s ⟶ TLCat.obj K δ t) (x : TLCat.obj K δ t ⟶ TLCat.obj K δ n) :
    w ≫ (show TLCat.obj K δ t ⟶ TLCat.obj K δ t from (f t).asHom) ≫ x ∈ capSubmodule K δ s n := by
  rcases Nat.lt_or_gt_of_ne hst with h | h
  · have h0 : w ≫ (show TLCat.obj K δ t ⟶ TLCat.obj K δ t from (f t).asHom) = 0 :=
      compose_eq_zero_of_lt (fun _ => IsUnit.mk0 δ hδ) h (f t).asHom
        (fun a ha => (compose_cupCap_eq_zero f hkill t a ha).2) w
    rw [← Category.assoc, h0, Limits.zero_comp]
    exact zero_mem _
  · rw [mem_capSubmodule_iff]
    refine compose_mem_capSpan δ ?_ _
    intro d _
    exact d.not_isMonic_of_lt h

variable (hf0 : f 0 = 1) (hf1 : f 1 = 1)
  (hrec : ∀ t : ℕ, ∃ c : K, TL.addStrand K δ (t + 1) (f (t + 1)) = f (t + 2) +
    c • (TL.addStrand K δ (t + 1) (f (t + 1)) * TL.gen K δ t (Nat.lt_succ_self _) *
      TL.addStrand K δ (t + 1) (f (t + 1))))

include hf0 hf1 hrec in
/-- **Resolution of the identity.** The identity of `n` is a combination of morphisms through the
elements `f (n - 2 * p)`, `p ≤ n / 2`. -/
theorem id_mem_span_through (n : ℕ) :
    (𝟙 (TLCat.obj K δ n)) ∈ Submodule.span K
      (⋃ i : {p : ℕ // p ≤ n / 2}, Set.range
        fun q : (TLCat.obj K δ n ⟶ TLCat.obj K δ (n - 2 * i.1)) ×
            (TLCat.obj K δ (n - 2 * i.1) ⟶ TLCat.obj K δ n) =>
          q.1 ≫ (show TLCat.obj K δ (n - 2 * i.1) ⟶ TLCat.obj K δ (n - 2 * i.1) from
            (f (n - 2 * i.1)).asHom) ≫ q.2) := by
  choose c hc using hrec
  have key := id_mem_span_of_wenzl (δ := δ) (J := fun _ _ => ⊥)
    (fun x y hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, Limits.zero_comp])
    (fun x y hy => by rw [Submodule.mem_bot] at hy ⊢; rw [hy, Limits.comp_zero])
    (fun x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
    (fun j => (f j).asHom) c (congrArg End.asHom hf0) (congrArg End.asHom hf1)
    (fun j => eq_sub_iff_add_eq.mpr (hc j).symm) (n + 1) n (by omega)
  refine (sup_le ((AddSubgroup.closure_le _).2 ?_) bot_le :
    ThroughIdempotents.span (TLCat.obj K δ) (fun _ _ => ⊥)
      (fun t => (show TLCat.obj K δ t ⟶ TLCat.obj K δ t from (f t).asHom)) (n + 1) n ≤
    (Submodule.span K _).toAddSubgroup) key
  rintro x ⟨j, u, v, hj, -, rfl⟩
  by_cases hpar : Even (n + j)
  · obtain ⟨p, hp⟩ : ∃ p, j + 2 * p = n := by
      obtain ⟨r, hr⟩ := hpar
      exact ⟨r - j, by omega⟩
    have hj' : n - 2 * p = j := by omega
    subst hj'
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨⟨p, by omega⟩, ⟨(u, v), rfl⟩⟩)
  · have hempty : IsEmpty (Diagram n j) := by
      rw [← Fintype.card_eq_zero_iff, card_diagram, ite_eq_right hpar]
    have hu : u = 0 := Finsupp.ext fun d => (hempty.false d).elim
    rw [hu, Limits.zero_comp]
    exact zero_mem _

omit hδ in
/-- The combinations of diagrams that are not monic do not exhaust the morphisms from `t` to
`t + 2 * p`. -/
theorem capSubmodule_ne_top {t p n : ℕ} (h : t + 2 * p = n) : capSubmodule K δ t n ≠ ⊤ := by
  classical
  obtain ⟨d, hd⟩ := Diagram.exists_isMonic t p n h
  intro htop
  have h1 : (show TLCat.obj K δ t ⟶ TLCat.obj K δ n from Finsupp.single d 1) ∈
      capSubmodule K δ t n := by
    rw [htop]; exact Submodule.mem_top
  have h2 : d ∈ (Finsupp.single d (1 : K)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  exact (mem_capSubmodule_iff _).1 h1 h2 hd

include hδ hone hkill hf0 hf1 hrec in
/-- **Generic structure of the Temperley–Lieb algebra.** Let `δ ≠ 0` in a field and let `f t`
be elements of the Temperley–Lieb algebras on `t` strands with coefficient one at the identity
diagram, annihilated by all generators on both sides, and related by a recursion of Wenzl's
type. Then the algebra on `n` strands is semisimple, its standard modules with `p ≤ n / 2` are
simple and pairwise non-isomorphic, and every simple module is isomorphic to one of them. -/
theorem isSemisimpleRing_and_standardModule (n : ℕ) :
    IsSemisimpleRing (TL K δ n) ∧
      (∀ p : ℕ, p ≤ n / 2 → IsSimpleModule (TL K δ n) (StandardModule K δ n p)) ∧
      (∀ p p' : ℕ, p ≤ n / 2 → p' ≤ n / 2 →
        Nonempty (StandardModule K δ n p ≃ₗ[TL K δ n] StandardModule K δ n p') → p = p') ∧
      ∀ (S : Type*) [AddCommGroup S] [Module (TL K δ n) S], IsSimpleModule (TL K δ n) S →
        ∃ p : ℕ, p ≤ n / 2 ∧ Nonempty (S ≃ₗ[TL K δ n] StandardModule K δ n p) := by
  let ι : Type := {p : ℕ // p ≤ n / 2}
  let X : ι → TLCat K δ := fun i => TLCat.obj K δ (n - 2 * i.1)
  let e : ∀ i : ι, X i ⟶ X i := fun i => (f (n - 2 * i.1)).asHom
  let N : ∀ i : ι, Submodule (End (TLCat.obj K δ n)) (X i ⟶ TLCat.obj K δ n) :=
    fun i => capSubmodule K δ (n - 2 * i.1) n
  have h1 : ∀ i, ∀ x ∈ N i, e i ≫ x = 0 := fun i x hx =>
    comp_eq_zero_of_mem_capSubmodule hδ f hkill hx
  have h2 : ∀ i (x : X i ⟶ TLCat.obj K δ n), e i ≫ x - x ∈ N i := fun i x =>
    comp_sub_mem_capSubmodule f hone x
  have h3 : ∀ i (b : X i ⟶ X i), ∃ c : K, b ≫ e i = c • e i := fun i b =>
    exists_comp_eq_smul hδ f hkill b
  have h4 : ∀ i j : ι, i ≠ j → ∀ (w : X j ⟶ X i) (x : X i ⟶ TLCat.obj K δ n),
      w ≫ e i ≫ x ∈ N j := by
    intro i j hij w x
    refine comp_comp_mem_capSubmodule hδ f hkill ?_ w x
    intro h
    apply hij
    apply Subtype.ext
    have := i.2
    have := j.2
    omega
  have h5 := id_mem_span_through f hf0 hf1 hrec n
  have h6 : ∀ i : ι, N i ≠ ⊤ := fun i => capSubmodule_ne_top (p := i.1) (by have := i.2; omega)
  have : FiniteDimensional K (End (TLCat.obj K δ n)) :=
    Module.Finite.of_surjective (TL.toDiagrams K δ n).symm.toLinearMap (TL.toDiagrams K δ n).symm.surjective
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact CatLib.CellCategory.isSemisimpleRing h1 h2 h3 h4 h5 h6
  · intro p hp
    exact CatLib.CellCategory.isSimpleModule h3 h4 h5 h2 h6 (⟨p, hp⟩ : ι)
  · intro p p' hp hp' hiso
    by_contra hne
    have := CatLib.CellCategory.isEmpty_linearEquiv h3 h4 h5 h2 h6 (i := (⟨p, hp⟩ : ι))
      (j := (⟨p', hp'⟩ : ι)) (fun h => hne (congrArg Subtype.val h))
    obtain ⟨E⟩ := hiso
    exact this.false E
  · intro S _ _ hS
    let _ : Module (End (TLCat.obj K δ n)) S := inferInstanceAs (Module (TL K δ n) S)
    have hS' : IsSimpleModule (End (TLCat.obj K δ n)) S := hS
    obtain ⟨i, hi⟩ := CatLib.CellCategory.exists_linearEquiv h1 h2 h3 h4 h5 h6 S
    exact ⟨i.1, i.2, hi⟩

end generic

end CatLib.TemperleyLieb

/-
Generic semisimplicity of the Temperley–Lieb algebras: proof.
-/

namespace CatLib.TemperleyLieb

/-- Route: the published proof (Ridout and Saint-Aubin, Corollary 4.6) cites four results:
Proposition 4.5 (the standard modules are irreducible, from the Gram determinants), Corollary 3.7
(they are pairwise distinct), Equation (2.11) (the squares of their dimensions add up to the
dimension of the algebra) and Proposition B.2 (these facts give semisimplicity and completeness).
Departure: neither Gram determinants nor a count of dimensions are used; all four are obtained
from the Jones–Wenzl idempotents, in `isSemisimpleRing_and_standardModule`. For `q` not a root of
unity the values `S j (q + q⁻¹)` of the Chebyshev polynomials, which are the quantum integers
`[j + 1]`, do not vanish (`QuantumInteger.eval_S_ne_zero`), so Wenzl's recursion
(`jonesWenzl_add_two`) defines the elements `jonesWenzl ℂ (q + q⁻¹) t` for every `t`, with
coefficient one at the identity diagram (`eps_jonesWenzl`) and annihilated by the generators
(`gen_mul_jonesWenzl`, `jonesWenzl_mul_gen`). Modulo the diagrams that are not monic, such an
element acts as the identity on the morphisms from `n - 2 p` to `n` points, and it kills those
diagrams, so the standard modules are the cell modules of a family of pairwise orthogonal
primitive idempotents. In place of Proposition 4.5: `CatLib.CellCategory.isSimpleModule`. In place of
Corollary 3.7: `CatLib.CellCategory.isEmpty_linearEquiv`. In place of Equation (2.11) and Proposition
B.2: the recursion resolves the identity of `n` points into morphisms through these idempotents
on `n - 2 p` points (`id_mem_span_through`), which gives semisimplicity
(`CatLib.CellCategory.isSemisimpleRing`) and that every simple module is a standard module
(`CatLib.CellCategory.exists_linearEquiv`). -/
theorem isSemisimpleRing_and_standardModule_classification (q : ℂ) (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (n : ℕ) (hn : 0 < n) :
    IsSemisimpleRing (TL ℂ (q + q⁻¹) n) ∧
      (∀ p : ℕ, p ≤ n / 2 →
        IsSimpleModule (TL ℂ (q + q⁻¹) n) (StandardModule ℂ (q + q⁻¹) n p)) ∧
      (∀ p p' : ℕ, p ≤ n / 2 → p' ≤ n / 2 →
        Nonempty (StandardModule ℂ (q + q⁻¹) n p ≃ₗ[TL ℂ (q + q⁻¹) n]
          StandardModule ℂ (q + q⁻¹) n p') → p = p') ∧
      ∀ (S : Type*) [AddCommGroup S] [Module (TL ℂ (q + q⁻¹) n) S],
        IsSimpleModule (TL ℂ (q + q⁻¹) n) S →
          ∃ p : ℕ, p ≤ n / 2 ∧
            Nonempty (S ≃ₗ[TL ℂ (q + q⁻¹) n] StandardModule ℂ (q + q⁻¹) n p) := by
  have _ := hn
  have hS : ∀ j : ℕ, (Polynomial.Chebyshev.S ℂ j).eval (q + q⁻¹) ≠ 0 :=
    QuantumInteger.eval_S_ne_zero (mul_inv_cancel₀ hq0)
      (fun m hm => by rw [← pow_mul]; exact hq (2 * m) (by omega))
  have hΔ : ∀ t j : ℕ, j < t → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (q + q⁻¹)) :=
    fun _ j _ => (hS j).isUnit
  have hδ : q + q⁻¹ ≠ 0 := by
    have h := hS 1
    rwa [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X] at h
  exact isSemisimpleRing_and_standardModule hδ (jonesWenzl ℂ (q + q⁻¹))
    (fun t => eps_jonesWenzl _ t)
    (fun t i hi => ⟨gen_mul_jonesWenzl (hΔ t) i hi, jonesWenzl_mul_gen (hΔ t) i hi⟩)
    jonesWenzl_zero jonesWenzl_one
    (fun t => ⟨_, eq_add_of_sub_eq (jonesWenzl_add_two t).symm⟩) n

end CatLib.TemperleyLieb
