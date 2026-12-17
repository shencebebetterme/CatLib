/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:48:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RootDistances

/-! # Specializing finitely many polynomial value comparisons

Near a nearest root, each polynomial valuation agrees with a monomial
in the radius on the corresponding interval of the value group. The
endpoints and all pairwise comparison thresholds form a finite set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Finset Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E F Γ : Type*} [Field E] [Field F] [Algebra E F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) [IsAlgClosed E]

private def radial (a : E) (p : E[X]) (r : Γ) :=
  v p.leadingCoeff * (p.roots.map fun b => max r (v (a-b))).prod

omit [IsAlgClosed E] in
private theorem monomial_at (a : E) (p : E[X]) (r : Γ) :
    ∃ (c : E) (k : ℕ), ∀ t, (∀ b ∈ p.roots, Same r t (v (a-b))) →
      radial v a p t = v c * t ^ k := by
  unfold radial
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨p.leadingCoeff, 0, by simp⟩
  | @cons b s ih =>
    obtain ⟨c, k, he⟩ := ih
    by_cases h : r ≤ v (a-b)
    · refine ⟨c * (a-b), k, fun t ht => ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm,
        he t (fun d hd => ht d (Multiset.mem_cons_of_mem hd)),
        max_eq_right ((ht b (Multiset.mem_cons_self ..)).le.mp h), map_mul]
      ac_rfl
    · refine ⟨c, k+1, fun t ht => ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm,
        he t (fun d hd => ht d (Multiset.mem_cons_of_mem hd)),
        max_eq_left (le_of_not_ge (mt (ht b (Multiset.mem_cons_self ..)).le.mpr h)), pow_succ]
      ac_rfl

private theorem radial_aeval (w : Valuation F Γ) (a : E) (x : F) (p : E[X]) (r : Γ)
    (h : ∀ b ∈ p.roots, w (x - algebraMap E F b) =
      max r (w.comap (algebraMap E F) (a-b))) :
    w (aeval x p) = radial (w.comap (algebraMap E F)) a p r := by
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C, map_mul]
  unfold radial
  congr 1
  generalize p.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, map_sub, aeval_X, aeval_C,
      h b (Multiset.mem_cons_self ..), ih (fun d hd => h d (Multiset.mem_cons_of_mem hd)),
      Multiset.map_cons, Multiset.prod_cons]

private theorem radial_eval (a y : E) (p : E[X]) (r : Γ)
    (h : ∀ b ∈ p.roots, v (y-b) = max r (v (a-b))) :
    v (eval y p) = radial v a p r := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, map_mul]
  unfold radial
  congr 1
  generalize p.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
      h b (Multiset.mem_cons_self ..), ih (fun d hd => h d (Multiset.mem_cons_of_mem hd)),
      Multiset.map_cons, Multiset.prod_cons]

theorem polynomial_comparisons (w : Valuation F Γ) {u : E} (hu : 1 < w (algebraMap E F u))
    {x : F} (hx : Transcendental E x) (s : Finset E[X]) :
    ∃ y : E, ∀ p ∈ s, ∀ q ∈ s, w (aeval x p) < w (aeval x q) ↔
      w (algebraMap E F (eval y p)) < w (algebraMap E F (eval y q)) := by
  let v := w.comap (algebraMap E F)
  let S := insert (0 : E) (s.biUnion fun p => p.roots.toFinset)
  have hs (p) (hp : p ∈ s) (b) (hb : b ∈ p.roots) : b ∈ S :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨p, hp, Multiset.mem_toFinset.mpr hb⟩)
  obtain ⟨a, _, ha⟩ := S.exists_min_image (fun b => w (x - algebraMap E F b))
    ⟨0, mem_insert_self ..⟩
  let r := w (x - algebraMap E F a)
  have hr : 0 < r := by
    apply lt_of_le_of_ne zero_le
    intro hz
    have he := sub_eq_zero.mp (w.zero_iff.mp hz.symm)
    exact hx (he.symm ▸ isAlgebraic_algebraMap (x := a))
  choose c k he using fun p => monomial_at v a p r
  choose d hd using fun z : E[X] × E[X] => threshold v (c z.1) (c z.2) (k z.1) (k z.2)
  obtain ⟨t, ht, hcut⟩ := realize_cut v (u := u) hu hr
    ((S.image fun b => a-b) ∪ (s ×ˢ s).image d)
  obtain ⟨y, hy⟩ := sphere v a t ht S
  have h1 (p) (hp : p ∈ s) : w (aeval x p) = v (c p) * r ^ k p := by
    rw [radial_aeval w a x p r, he p r (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)]
    intro b hb
    rw [Valuation.comap_apply, map_sub (algebraMap E F)]
    exact nearest w (ha b (hs p hp b hb))
  have h2 (p) (hp : p ∈ s) : v (eval y p) = v (c p) * v t ^ k p := by
    rw [radial_eval v a y p (v t) (fun b hb => hy b (hs p hp b hb))]
    exact he p _ fun b hb => hcut _ (mem_union_left _ (mem_image_of_mem _ (hs p hp b hb)))
  refine ⟨y, fun p hp q hq => ?_⟩
  change _ ↔ v (eval y p) < v (eval y q)
  rw [h1 p hp, h1 q hq, h2 p hp, h2 q hq]
  exact hd (p,q) r (v t) hr ht
    (hcut _ (mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨hp, hq⟩))))

end CatLib.Frobenius.ValuedDescent
