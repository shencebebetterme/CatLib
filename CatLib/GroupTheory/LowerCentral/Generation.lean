/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, GroupTheory/LowerCentralGeneration, GroupTheory/LowerCentralBracket, GroupTheory/LowerCentralLieSpan.
-/
module

public import CatLib.GroupTheory.CentralCommutator
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Lie.Subalgebra

@[expose] public section

/-
Subgroups that generate a group modulo the terms of its lower central series.
-/

/-!
# Generation modulo the lower central series

A subgroup `H` of a nilpotent group `N` with `H [N, N] = N` is the whole group.  Hence a subgroup
of any group `G` that, together with the commutator subgroup, generates `G` also generates `G`
together with each term of the lower central series: a family of elements whose images generate
the abelianised group generates the group modulo every term of its lower central series.

## Main results

* `Subgroup.eq_top_of_sup_commutator_eq_top`: the statement for nilpotent groups.
* `Subgroup.sup_lowerCentralSeries_eq_top`: the statement for the terms of the lower central
  series of any group.
* `Subgroup.exists_inv_mul_mem_lowerCentralSeries`: the same for the range of a homomorphism.
-/

open scoped commutatorElement

/-- **Generators of a nilpotent group.**  A subgroup of a nilpotent group that generates the
group together with the commutator subgroup is the whole group. -/
theorem Subgroup.eq_top_of_sup_commutator_eq_top {N : Type*} [Group N] [Group.IsNilpotent N]
    (H : Subgroup N) (h : H ⊔ _root_.commutator N = ⊤) : H = ⊤ := by
  revert H
  refine Group.nilpotent_center_quotient_ind
    (P := fun N _ _ => ∀ H : Subgroup N, H ⊔ _root_.commutator N = ⊤ → H = ⊤) N
    (fun N _ _ H _ => Subsingleton.elim _ _) fun N _ _ ih H h => ?_
  -- the image of `H` in the quotient by the centre is everything
  have h1 : H.map (QuotientGroup.mk' (Subgroup.center N)) = ⊤ := by
    apply ih
    have h' := congrArg (Subgroup.map (QuotientGroup.mk' (Subgroup.center N))) h
    rwa [Subgroup.map_sup, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h'
  -- so every element is the product of an element of `H` and a central element
  have h2 : ∀ g : N, ∃ a ∈ H, ∃ z ∈ Subgroup.center N, a * z = g := by
    intro g
    have hg : QuotientGroup.mk' (Subgroup.center N) g ∈
        H.map (QuotientGroup.mk' (Subgroup.center N)) := by
      rw [h1]
      exact Subgroup.mem_top _
    obtain ⟨a, ha, hag⟩ := hg
    exact ⟨a, ha, a⁻¹ * g, QuotientGroup.eq.1 hag, mul_inv_cancel_left a g⟩
  -- and the commutators lie in `H`
  have h3 : _root_.commutator N ≤ H := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨a', ha', z, hz, rfl⟩ := h2 a
    obtain ⟨b', hb', z', hz', rfl⟩ := h2 b
    rw [commutatorElement_mul_left_central hz, commutatorElement_mul_right_central hz',
      commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha' hb') (H.inv_mem ha')) (H.inv_mem hb')
  exact (sup_eq_left.2 h3).symm.trans h

/-- **Generation modulo the lower central series.**  A subgroup `H` of a group `G` that
generates `G` together with the commutator subgroup also generates `G` together with each term
of the lower central series of `G`. -/
theorem Subgroup.sup_lowerCentralSeries_eq_top {G : Type*} [Group G] (H : Subgroup G)
    (h : H ⊔ _root_.commutator G = ⊤) (n : ℕ) :
    H ⊔ (⊤ : Subgroup G).lowerCentralSeries n = ⊤ := by
  obtain ⟨L, hL⟩ : ∃ L : Subgroup G, L = (⊤ : Subgroup G).lowerCentralSeries n := ⟨_, rfl⟩
  have hLn : L.Normal := by
    rw [hL]
    infer_instance
  rw [← hL]
  -- the quotient by the term of the lower central series is nilpotent
  have hnil : Group.IsNilpotent (G ⧸ L) := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨n, ?_⟩
    have h' := Subgroup.map_lowerCentralSeries (⊤ : Subgroup G) (QuotientGroup.mk' L) n
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective L), ← hL,
      QuotientGroup.map_mk'_self] at h'
    exact h'.symm
  have h1 : H.map (QuotientGroup.mk' L) = ⊤ := by
    apply Subgroup.eq_top_of_sup_commutator_eq_top
    have h' := congrArg (Subgroup.map (QuotientGroup.mk' L)) h
    rwa [Subgroup.map_sup, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h'
  rw [eq_top_iff]
  intro g _
  have hg : QuotientGroup.mk' L g ∈ H.map (QuotientGroup.mk' L) := by
    rw [h1]
    exact Subgroup.mem_top _
  obtain ⟨a, ha, hag⟩ := hg
  have h4 : a⁻¹ * g ∈ L := QuotientGroup.eq.1 hag
  rw [← mul_inv_cancel_left a g]
  exact Subgroup.mul_mem_sup ha h4

/-- The range of a homomorphism that is trivial on no nontrivial abelian quotient generates
modulo every term of the lower central series. -/
theorem Subgroup.exists_inv_mul_mem_lowerCentralSeries {G : Type*} [Group G] {F : Type*}
    [Group F] (f : F →* G) (h : f.range ⊔ _root_.commutator G = ⊤) (q : ℕ) (g : G) :
    ∃ w, (f w)⁻¹ * g ∈ (⊤ : Subgroup G).lowerCentralSeries q := by
  have hg : g ∈ f.range ⊔ (⊤ : Subgroup G).lowerCentralSeries q := by
    rw [Subgroup.sup_lowerCentralSeries_eq_top _ h q]
    exact Subgroup.mem_top g
  obtain ⟨_, ⟨w, rfl⟩, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  exact ⟨w, by rwa [inv_mul_cancel_left]⟩

/-
Commutators modulo the next term of the lower central series.
-/

/-!
# Commutators modulo the next term of the lower central series

For elements in terms of the lower central series of a group, numbered from `0`, the commutator
of conjugates agrees with the commutator modulo the next term, the commutator is multiplicative
in each argument modulo the next term, and each term is generated modulo the next one by the
commutators of the elements of the term before it with generators of the group.

## Main results

* `Subgroup.commutator_conj_div_mem_lowerCentralSeries`: commutators of conjugates.
* `Subgroup.lowerCentralSeries_succ_le_closure_sup`: generation modulo the next term.
-/

open scoped commutatorElement

namespace Subgroup

variable {G : Type*} [Group G]

/-- Modulo the term `2` of the lower central series, the commutator of two elements does not
change when they are conjugated. -/
theorem commutator_conj_div_mem_lowerCentralSeries (q p x y : G) :
    ⁅q * x * q⁻¹, p * y * p⁻¹⁆ * ⁅x, y⁆⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2)
  have hc : ∀ a b : G, π ⁅a, b⁆ ∈ Subgroup.center _ := by
    intro a b
    rw [Subgroup.mem_center_iff]
    intro h
    induction h using QuotientGroup.induction_on with
    | H c =>
      have h2 : ⁅⁅a, b⁆, c⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
        commutator_mem_commutator (commutator_mem_commutator (mem_top a) (mem_top b)) (mem_top c)
      have h3 : π ⁅⁅a, b⁆, c⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h2
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h3
      exact h3.symm
  have hconj : ∀ a b : G, π (a * b * a⁻¹) = π b * π ⁅b⁻¹, a⁆ := fun a b => by
    rw [← map_mul, commutatorElement_def]
    exact congrArg π (by group)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
  change π _ = π _
  rw [map_commutatorElement, map_commutatorElement, hconj, hconj,
    commutatorElement_mul_left_central (hc _ _),
    commutatorElement_mul_right_central (hc _ _)]

/-- If conjugates of two elements commute, then their commutator lies in the term `2` of the
lower central series. -/
theorem commutator_mem_lowerCentralSeries_two_of_commute_conj {q p x y : G}
    (h : Commute (q * x * q⁻¹) (p * y * p⁻¹)) : ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  have h' := commutator_conj_div_mem_lowerCentralSeries q p x y
  rwa [commutatorElement_eq_one_iff_mul_comm.mpr h.eq, one_mul, inv_mem_iff] at h'

/-- If the set `S` generates the group, then each term of the lower central series is generated,
modulo the next one, by the commutators of the elements of the term before it with elements of
`S`. -/
theorem lowerCentralSeries_succ_le_closure_sup {S : Set G} (hS : closure S = ⊤) (k : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries (k + 1) ≤
      closure {c | ∃ g ∈ (⊤ : Subgroup G).lowerCentralSeries k, ∃ s ∈ S, ⁅g, s⁆ = c} ⊔
        (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  set C := {c | ∃ g ∈ (⊤ : Subgroup G).lowerCentralSeries k, ∃ s ∈ S, ⁅g, s⁆ = c}
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 2))
  have key : ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries k, ∀ h : G,
      π ⁅g, h⁆ ∈ (closure C).map π := by
    intro g hg h
    have hcent : ∀ s a : G, π (a * ⁅g, s⁆ * a⁻¹) = π ⁅g, s⁆ := fun s a => by
      have h2 : ⁅⁅g, s⁆, a⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) :=
        commutator_mem_commutator (commutator_mem_commutator hg (mem_top s)) (mem_top a)
      have h3 : π ⁅⁅g, s⁆, a⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h2
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h3
      rw [map_mul, map_mul, map_inv, ← h3, mul_inv_cancel_right]
    have hh : h ∈ closure S := by rw [hS]; exact mem_top h
    induction hh using closure_induction with
    | mem s hs => exact mem_map_of_mem π (subset_closure ⟨g, hg, s, hs, rfl⟩)
    | one =>
      rw [commutatorElement_one_right, map_one]
      exact one_mem _
    | mul a b _ _ ha hb =>
      have e : ⁅g, a * b⁆ = ⁅g, a⁆ * (a * ⁅g, b⁆ * a⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [e, map_mul, hcent]
      exact mul_mem ha hb
    | inv a _ ha =>
      have e : ⁅g, a⁻¹⁆ = (a⁻¹ * ⁅g, a⁆ * a⁻¹⁻¹)⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [e, map_inv, hcent]
      exact inv_mem ha
  have h1 : ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).map π ≤ (closure C).map π :=
    map_le_iff_le_comap.mpr (commutator_le.mpr fun g hg h _ => key g hg h)
  intro x hx
  obtain ⟨c, hc, e⟩ := h1 (mem_map_of_mem π hx)
  rw [← mul_inv_cancel_left c x]
  exact mul_mem (mem_sup_left hc) (mem_sup_right (QuotientGroup.eq.mp e))

end Subgroup

/-
Lie elements that come from the lower central series of a group.
-/

/-!
# Lie elements that come from the lower central series

Let maps `c k` from a group into a Lie algebra be additive on the term `k` of the lower central
series, vanish on the term `k + 1` and take commutators to brackets, as the classes in the
associated graded Lie algebra do. If a set `S` generates the group, then all their values lie in
the Lie subalgebra generated by the values of `c 0` on `S`
(`Subgroup.mem_lieSpan_of_mem_lowerCentralSeries`).
-/

open scoped commutatorElement

namespace Subgroup

variable {G : Type*} [Group G] {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
  (c : ℕ → G → L)

/-- The values of maps of the lower central series into a Lie algebra that are additive, vanish on
the next term and take commutators to brackets lie in the Lie subalgebra generated by the values
on a generating set of the group. -/
theorem mem_lieSpan_of_mem_lowerCentralSeries {S : Set G} (hS : closure S = ⊤)
    (hmul : ∀ k, ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries k,
      ∀ h ∈ (⊤ : Subgroup G).lowerCentralSeries k, c k (g * h) = c k g + c k h)
    (hnext : ∀ k, ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1), c k g = 0)
    (hbracket : ∀ k, ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries k, ∀ h : G,
      c (k + 1) ⁅g, h⁆ = ⁅c k g, c 0 h⁆) :
    ∀ k, ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries k,
      c k g ∈ LieSubalgebra.lieSpan R L (c 0 '' S) := by
  intro k
  set M := LieSubalgebra.lieSpan R L (c 0 '' S)
  have h1 : ∀ k, c k 1 = 0 := fun k => hnext k 1 (one_mem _)
  -- the elements of the term `k` with value in the subalgebra form a subgroup
  have hsub : ∀ k, ∀ T : Set G, T ⊆ (⊤ : Subgroup G).lowerCentralSeries k →
      (∀ g ∈ T, c k g ∈ M) → ∀ g ∈ closure T, g ∈ (⊤ : Subgroup G).lowerCentralSeries k ∧
        c k g ∈ M := by
    intro k T hT hM g hg
    induction hg using closure_induction with
    | mem g hg => exact ⟨hT hg, hM g hg⟩
    | one => exact ⟨one_mem _, by rw [h1]; exact zero_mem M⟩
    | mul a b _ _ ha hb =>
      exact ⟨mul_mem ha.1 hb.1, by rw [hmul k a ha.1 b hb.1]; exact add_mem ha.2 hb.2⟩
    | inv a _ ha =>
      refine ⟨inv_mem ha.1, ?_⟩
      have h := hmul k a ha.1 a⁻¹ (inv_mem ha.1)
      rw [mul_inv_cancel, h1, eq_comm, add_eq_zero_iff_neg_eq] at h
      rw [← h]
      exact neg_mem ha.2
  have hS0 : ∀ s : G, c 0 s ∈ M := fun s =>
    (hsub 0 S (fun _ _ => mem_top _)
      (fun g hg => LieSubalgebra.subset_lieSpan ⟨g, hg, rfl⟩) s (hS.symm ▸ mem_top s)).2
  induction k with
  | zero => exact fun g _ => hS0 g
  | succ k ih =>
    intro g hg
    set T := {x | ∃ g ∈ (⊤ : Subgroup G).lowerCentralSeries k, ∃ s ∈ S, ⁅g, s⁆ = x}
    have hT : T ⊆ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
      rintro _ ⟨a, ha, s, -, rfl⟩
      exact commutator_mem_commutator ha (mem_top s)
    have hTM : ∀ x ∈ T, c (k + 1) x ∈ M := by
      rintro _ ⟨a, ha, s, -, rfl⟩
      rw [hbracket k a ha s]
      exact M.lie_mem (ih a ha) (hS0 s)
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      mem_sup_of_normal_right.mp (lowerCentralSeries_succ_le_closure_sup hS k hg)
    obtain ⟨ha', haM⟩ := hsub (k + 1) T hT hTM a ha
    rw [hmul (k + 1) a ha' b (lowerCentralSeries_antitone _ (Nat.le_succ _) hb),
      hnext (k + 1) b hb, add_zero]
    exact haM

end Subgroup
