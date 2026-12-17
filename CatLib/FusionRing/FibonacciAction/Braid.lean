/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 11:17:00 +08:00
-/
module

public import CatLib.FusionRing.FibonacciAction

/-! # Two-color components of Fibonacci actions

An entry reached by following every matching edge of one braid word is
positive. The other word must reach the same endpoint, possibly using
loops. This bounds a connected component by four vertices for commuting
colors and six for adjacent colors. See *The Morita class of the Fibonacci
Hecke category of type A3*, sections 3 and 6.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsFibonacciAction

open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℤ} (h : IsFibonacciAction A) (g : IsFibonacciAction B)

/-- All vertices reached from `i` by positive entries of either matrix. -/
def component (A B : Matrix ι ι ℤ) (i : ι) : Finset ι :=
  Finset.univ.filter (Relation.ReflTransGen (fun j k => A j k ≠ 0 ∨ B j k ≠ 0) i)

omit [DecidableEq ι] in
theorem mem_component {i j : ι} :
    j ∈ component A B i ↔ Relation.ReflTransGen (fun s t => A s t ≠ 0 ∨ B s t ≠ 0) i j := by
  simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]

include h

/-- Multiplication by one color has at most two terms in each entry. -/
theorem mul_apply (M : Matrix ι ι ℤ) (i j : ι) :
    (A * M) i j = A i i * M i j + M (h.partner i) j := by
  rw [Matrix.mul_apply]
  simpa only [Int.cast_id] using h.sum_row i (fun k => M k j)

theorem support {i j : ι} (nz : A i j ≠ 0) : j = i ∨ j = h.partner i :=
  by_contra fun e => nz (h.zero (not_or.mp e).1 (not_or.mp e).2)

private theorem mul_support {M : Matrix ι ι ℤ} {i j : ι} (nz : (A * M) i j ≠ 0) :
    M i j ≠ 0 ∨ M (h.partner i) j ≠ 0 := by
  by_contra! e
  simp [h.mul_apply, e.1, e.2] at nz

/-- Every finite set closed under the matching has even size. -/
theorem even_card_of_closed {s : Finset ι} (closed : ∀ i ∈ s, h.partner i ∈ s) :
    Even s.card := by
  let p : s → s := fun i => ⟨h.partner i, closed i i.property⟩
  have hp : Function.Involutive p := fun i => Subtype.ext (h.involutive i)
  rw [← Fintype.card_coe, ← Int.even_coe_nat]
  refine ⟨∑ i : s, A i i, ?_⟩
  have eq : ∑ i : s, A (h.partner i) (h.partner i) = ∑ i : s, A i i :=
    Equiv.sum_comp (hp.toPerm p) (fun i : s => A i i)
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i : s => fun _ => h.one_loop i)
  simpa only [Finset.sum_add_distrib, eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using t.symm

theorem even_component (B : Matrix ι ι ℤ) (i : ι) : Even (component A B i).card := by
  apply h.even_card_of_closed
  intro j hj
  exact mem_component.mpr ((mem_component.mp hj).tail (.inl (by rw [h.edge]; decide)))

include g
local notation "a" => h.partner
local notation "b" => g.partner

private theorem mul_pos (i : ι) : 0 < (A * B) i (b (a i)) := by
  rw [h.mul_apply, g.edge]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (h.nonneg _ _) (g.nonneg _ _)) zero_lt_one

private theorem mul_cases {i j : ι} (nz : (A * B) i j ≠ 0) :
    j = i ∨ j = b i ∨ j = a i ∨ j = b (a i) := by
  rcases h.mul_support nz with p | p
  · exact (g.support p).imp_right Or.inl
  · exact Or.inr (Or.inr (g.support p))

/-- For commuting colors, their matching involutions also commute. -/
theorem commute_partner (comm : A * B = B * A) (i : ι) : b (a i) = a (b i) := by
  have nz := (h.mul_pos g i).ne'
  rw [comm] at nz
  rcases g.mul_cases h nz with e | e | e | e
  · have eq : a i = b i := (g.involutive (a i)).symm.trans (congrArg b e)
    rw [e, ← eq, h.involutive i]
  · exact (g.partner_ne _ e).elim
  · exact (h.partner_ne i (g.involutive.injective e)).elim
  · exact e

/-- For a length-three braid, either the two paths of length two meet
at the given root or the two paths of length three meet there. -/
theorem braid_partner (braid : A * B * A = B * A * B) (i : ι) :
    b (a i) = a (b i) ∨ a (b (a i)) = b (a (b i)) := by
  have pos : 0 < (A * B * A) i (a (b (a i))) := by
    rw [Matrix.mul_assoc, h.mul_apply]
    apply add_pos_of_nonneg_of_pos _ (g.mul_pos h _)
    rw [g.mul_apply]
    exact mul_nonneg (h.nonneg _ _)
      (add_nonneg (mul_nonneg (g.nonneg _ _) (h.nonneg _ _)) (h.nonneg _ _))
  rw [braid, Matrix.mul_assoc] at pos
  rcases g.mul_support pos.ne' with p | p
  · rcases h.mul_cases g p with e | e | e | e
    · have eq := (h.involutive (b (a i))).symm.trans (congrArg a e)
      exact (g.partner_ne (a i) eq).elim
    · exact Or.inl ((h.involutive (b (a i))).symm.trans (congrArg a e))
    · have eq : a i = b i := (g.involutive (a i)).symm.trans
        (congrArg b (h.involutive.injective e))
      left
      rw [← eq, h.involutive i]
      exact h.involutive.injective e
    · exact (h.partner_ne _ e).elim
  · rcases h.mul_cases g p with e | e | e | e
    · exact Or.inl ((h.involutive (b (a i))).symm.trans (congrArg a e))
    · rw [g.involutive i] at e
      exact (g.partner_ne (a i) ((h.involutive (b (a i))).symm.trans (congrArg a e))).elim
    · exact (h.partner_ne i (g.involutive.injective (h.involutive.injective e))).elim
    · exact Or.inr e

private theorem component_subset {s : Finset ι} {i : ι} (hi : i ∈ s)
    (closed : ∀ j ∈ s, a j ∈ s ∧ b j ∈ s) : component A B i ⊆ s := by
  intro j hj
  rw [mem_component] at hj
  induction hj with
  | refl => exact hi
  | tail _ step ih =>
    rcases step with nz | nz
    · rcases h.support nz with rfl | rfl
      · exact ih
      · exact (closed _ ih).1
    · rcases g.support nz with rfl | rfl
      · exact ih
      · exact (closed _ ih).2

private theorem component_of_square {i : ι} (meet : b (a i) = a (b i)) :
    component A B i ⊆ {i, a i, b i, a (b i)} := by
  apply h.component_subset g (by simp)
  intro j hj
  have last : b (a (b i)) = a i := by rw [← meet, g.involutive (a i)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
  rcases hj with rfl | rfl | rfl | rfl <;>
    simp [meet, last, h.involutive _, g.involutive _]

private theorem component_of_hexagon {i : ι} (meet : a (b (a i)) = b (a (b i))) :
    component A B i ⊆ {i, a i, b i, a (b i), b (a i), a (b (a i))} := by
  apply h.component_subset g (by simp)
  intro j hj
  have last : b (a (b (a i))) = a (b i) := by rw [meet, g.involutive (a (b i))]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [← meet, last, h.involutive _, g.involutive _]

/-- The components of two commuting colors are double edges or squares. -/
theorem component_card_of_commute (comm : A * B = B * A) (i : ι) :
    (component A B i).card = 2 ∨ (component A B i).card = 4 := by
  have le : (component A B i).card ≤ 4 :=
    (Finset.card_le_card (h.component_of_square g (h.commute_partner g comm i))).trans
      Finset.card_le_four
  have pos := Finset.card_pos.mpr (show (component A B i).Nonempty from
    ⟨i, mem_component.mpr .refl⟩)
  obtain ⟨n,hn⟩ := h.even_component B i
  omega

/-- The length-three braid allows only double edges, squares and hexagons. -/
theorem component_card_of_braid (braid : A * B * A = B * A * B) (i : ι) :
    (component A B i).card = 2 ∨ (component A B i).card = 4 ∨
      (component A B i).card = 6 := by
  have le : (component A B i).card ≤ 6 := by
    rcases h.braid_partner g braid i with meet | meet
    · exact (Finset.card_le_card (h.component_of_square g meet)).trans
        (Finset.card_le_four.trans (by decide))
    exact (Finset.card_le_card (h.component_of_hexagon g meet)).trans Finset.card_le_six
  have pos := Finset.card_pos.mpr (show (component A B i).Nonempty from
    ⟨i, mem_component.mpr .refl⟩)
  obtain ⟨n,hn⟩ := h.even_component B i
  omega

private theorem reach {i j : ι} (p : j ∈ component A B i) :
    a j ∈ component A B i ∧ b j ∈ component A B i := by
  have r := mem_component.mp p
  exact ⟨mem_component.mpr (r.tail (.inl (by rw [h.edge]; decide))),
    mem_component.mpr (r.tail (.inr (by rw [g.edge]; decide)))⟩

private theorem double {i : ι} (same : a i = b i) :
    (component A B i).val = [i, a i] := by
  have eq : component A B i = ⟨[i, a i], by simp [(h.partner_ne i).symm]⟩ := by
    refine Finset.Subset.antisymm (h.component_subset g (by simp) ?_) ?_
    · intro j hj
      simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · simp [← same]
      · have bi : b (a i) = i := by rw [same, g.involutive i]
        simp [h.involutive i, bi]
    · intro j hj
      have r : i ∈ component A B i := mem_component.mpr .refl
      simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact r
      · exact (h.reach g r).1
  exact congrArg Finset.val eq

private theorem square {i : ι} (ne : a i ≠ b i) (meet : b (a i) = a (b i)) :
    (component A B i).val = [i, a i, b i, a (b i)] := by
  have nodup : [i, a i, b i, a (b i)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    have a₀ := h.partner_ne i
    have b₀ := g.partner_ne i
    have a₁ := h.partner_ne (b i)
    have ia := h.involutive i
    have iab := h.involutive (b i)
    grind
  have eq : component A B i = ⟨_,show (↑[i, a i, b i, a (b i)] : Multiset ι).Nodup from nodup⟩ := by
    ext j
    have r : i ∈ component A B i := mem_component.mpr .refl
    have s := h.reach g r
    have t := h.reach g s.2
    have u : j ∈ component A B i → j ∈ ({i, a i, b i, a (b i)} : Finset ι) :=
      fun p => h.component_of_square g meet p
    simp at u ⊢
    grind
  exact congrArg Finset.val eq

private theorem hexagon {i : ι} (ne : a i ≠ b i) (apart : b (a i) ≠ a (b i))
    (meet : a (b (a i)) = b (a (b i))) :
    (component A B i).val = [i, a i, b i, a (b i), b (a i), a (b (a i))] := by
  have nodup : [i, a i, b i, a (b i), b (a i), a (b (a i))].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    have a₀ := h.partner_ne i
    have b₀ := g.partner_ne i
    have a₁ := h.partner_ne (b i)
    have b₁ := g.partner_ne (a i)
    have a₂ := h.partner_ne (b (a i))
    have ia := h.involutive i
    have ib := g.involutive i
    have iab := h.involutive (b i)
    have iba := g.involutive (a i)
    have iaba := h.involutive (b (a i))
    grind
  have eq : component A B i =
      ⟨_,show (↑[i, a i, b i, a (b i), b (a i), a (b (a i))] : Multiset ι).Nodup from nodup⟩ := by
    ext j
    have r : i ∈ component A B i := mem_component.mpr .refl
    have s := h.reach g r
    have t := h.reach g s.2
    have v := h.reach g s.1
    have w := h.reach g v.2
    have u : j ∈ component A B i → j ∈ ({i, a i, b i, a (b i), b (a i), a (b (a i))} : Finset ι) :=
      fun p => h.component_of_hexagon g meet p
    simp at u ⊢
    grind
  exact congrArg Finset.val eq

private theorem square_loop {i : ι} (ne : a i ≠ b i)
    (loA : A i i = 0) (loB : B i i = 0) (comm : A * B = B * A) :
    A (b i) (b i) = 0 := by
  have eq := congrArg (fun M : Matrix ι ι ℤ => M i (b i)) comm.symm
  have z : B (a i) (b i) = 0 := g.zero ne.symm
    (fun e => (h.partner_ne i).symm (g.involutive.injective e))
  simpa only [h.mul_apply, g.mul_apply, loA, loB, zero_mul, zero_add, z] using eq

private theorem braid_row {i : ι} (loA : A i i = 0) (loB : B i i = 0)
    (braid : A * B * A = B * A * B) (j : ι) :
    B (a i) (a i) * A (a i) j + A (b (a i)) j =
      A (b i) (b i) * B (b i) j + B (a (b i)) j := by
  have eq := congrArg (fun M : Matrix ι ι ℤ => M i j) braid
  simpa only [Matrix.mul_assoc, h.mul_apply, g.mul_apply, loA, loB, zero_mul, zero_add] using eq

private theorem braid_loop {i : ι} (ne : a i ≠ b i)
    (loA : A i i = 0) (loB : B i i = 0) (braid : A * B * A = B * A * B) :
    B (a i) (a i) = B (a i) (a (b i)) := by
  have ai : A (a i) (a i) = 1 := by simpa [loA] using h.one_loop i
  have z : A (b (a i)) (a i) = 0 := by
    rw [h.symm]
    exact h.zero (g.partner_ne _) (by
      rw [h.involutive i]
      exact fun e => ne ((g.involutive (a i)).symm.trans (congrArg b e)))
  have z' : B (b i) (a i) = 0 :=
    g.zero ne (by rw [g.involutive i]; exact h.partner_ne _)
  have eq := h.braid_row g loA loB braid (a i)
  rw [ai, z, z', mul_one, mul_zero, add_zero, zero_add, g.symm (a (b i))] at eq
  exact eq

private theorem hexagon_loops {i : ι} (ne : a i ≠ b i) (apart : b (a i) ≠ a (b i))
    (loA : A i i = 0) (loB : B i i = 0) (braid : A * B * A = B * A * B) :
    B (a i) (a i) = 0 ∧ A (b i) (b i) = 0 ∧ A (b (a i)) (b (a i)) = 0 := by
  have ineq : a (b i) ≠ a i := fun e => g.partner_ne i (h.involutive.injective e)
  have z := (h.braid_loop g ne loA loB braid).trans (g.zero ineq apart.symm)
  have z' := (g.braid_loop h ne.symm loB loA braid.symm).trans
    (h.zero (fun e => h.partner_ne i (g.involutive.injective e)) apart)
  refine ⟨z, z', ?_⟩
  have eq := h.braid_row g loA loB braid (b (a i))
  rw [z, z', zero_mul, zero_mul, zero_add, zero_add, g.symm (a (b i))] at eq
  exact eq.trans (g.zero apart.symm (by rw [g.involutive (a i)]; exact ineq))

open scoped goldenRatio
variable {d : ι → ℝ} (pos : ∀ j, 0 < d j)
    (ha : ∀ j, ∑ k, (A j k : ℝ) * d k = φ * d j)
    (hb : ∀ j, ∑ k, (B j k : ℝ) * d k = φ * d j)
    {i : ι} (low : ∀ j ∈ component A B i, d i ≤ d j)

include pos ha hb low

private theorem minimal :
    A i i = 0 ∧ B i i = 0 ∧ d (a i) = φ * d i ∧ d (b i) = φ * d i := by
  have s := h.reach g (i := i) (j := i) (mem_component.mpr .refl)
  have loA := h.diag_of_le pos ha (low _ s.1)
  have loB := g.diag_of_le pos hb (low _ s.2)
  exact ⟨loA,loB,h.partner_weight ha loA,g.partner_weight hb loB⟩

/-- At a least-weight vertex, the exponents of a commuting component
relative to `d i` are `[0,1]` or `[0,1,1,2]`, counted with multiplicity. -/
theorem weights_of_commute (comm : A * B = B * A) :
    (component A B i).val.map d = [d i, φ * d i] ∨
    (component A B i).val.map d = [d i, φ * d i, φ * d i, φ ^ 2 * d i] := by
  obtain ⟨loA,loB,da,db⟩ := h.minimal g pos ha hb low
  by_cases same : a i = b i
  · left
    rw [h.double g same]
    simp [da]
  right
  have dab := h.partner_weight ha (h.square_loop g same loA loB comm)
  rw [h.square g same (h.commute_partner g comm i)]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, da, db, dab, pow_two, mul_assoc]

/-- At a least-weight vertex the length-three braid gives exponent lists
`[0,1]`, `[0,0,1,1]` or `[0,1,1,2,2,3]`. The square has two minima. -/
theorem weights_of_braid (braid : A * B * A = B * A * B) :
    (component A B i).val.map d = [d i, φ * d i] ∨
    (component A B i).val.map d = [d i, d i, φ * d i, φ * d i] ∨
    (component A B i).val.map d =
      [d i, φ * d i, φ * d i, φ ^ 2 * d i, φ ^ 2 * d i, φ ^ 3 * d i] := by
  obtain ⟨loA,loB,da,db⟩ := h.minimal g pos ha hb low
  by_cases same : a i = b i
  · left
    rw [h.double g same]
    simp [da]
  right
  by_cases meet : b (a i) = a (b i)
  · left
    have loop : B (a i) (a i) = 1 := by
      rw [h.braid_loop g same loA loB braid, ← meet, g.edge]
    have lo : B (b (a i)) (b (a i)) = 0 := by
      have := g.one_loop (a i)
      omega
    have dab : d (a (b i)) = d i := by
      have e := g.partner_weight hb lo
      rw [g.involutive (a i), da, meet] at e
      exact mul_left_cancel₀ Real.goldenRatio_ne_zero e.symm
    rw [h.square g same meet]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, da, db, dab]
    apply Quot.sound
    exact List.Perm.cons _ ((List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ [_]))
  right
  have endpt := (h.braid_partner g braid i).resolve_left meet
  obtain ⟨z,z',z''⟩ := h.hexagon_loops g same meet loA loB braid
  have dba := g.partner_weight hb z
  have dab := h.partner_weight ha z'
  have daba := h.partner_weight ha z''
  rw [h.hexagon g same meet endpt]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, da, db, dab, dba, daba,
    pow_succ, pow_zero, one_mul, mul_assoc]

end CatLib.IsFibonacciAction
