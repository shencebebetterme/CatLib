/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:26:53 +08:00
-/
module

public import CatLib.Modular.WZW.WeylFiltration
public import CatLib.HopfAlgebra.Quantum.Cartan.PositiveVector
public import CatLib.HopfAlgebra.Quantum.FrobeniusTop
public import CatLib.HopfAlgebra.Quantum.HighestExistenceFinite

/-! # Uniform bounds for cyclic type-one highest-weight modules

The prescribed integral toral character replaces the nonsingularity
condition on the quantum factorials. Lowering operators decrease height
and cannot increase level. The dual level bound supplies a uniform lower
bound on height, hence a finite list of spanning words for all cyclic
modules with a given highest weight at the fixed parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (t : DynkinType) (k : ℕ)
local notation "I" => Fin t.rank
local notation "D" => t.quantumDatum k

/-- The pivot word supplies a strictly positive vector sent to the constant
vector two by the Cartan matrix in the quantum-group convention. -/
theorem quantumDatum_isFiniteType :
    (D).toCartanDatum.IsFiniteType := by
  have row (i : I) : ∑ j, t.cartan j i * (t.pivotWord.count j : ℤ) = 2 := by
    apply mul_left_cancel₀ (show (t.d i : ℤ) ≠ 0 by exact_mod_cast (t.d_pos i).ne')
    rw [← t.pivotWord_pairing k]
    suffices ∀ w : List I, (t.d i : ℤ) * (∑ j, t.cartan j i * (w.count j : ℤ)) =
        wordPairing (D) w i from this _
    intro w
    induction w with
    | nil => simp [wordPairing]
    | cons j w ih =>
      change _ = (t.d j : ℤ) * t.cartan i j + wordPairing (D) w i
      simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ih]
      rw [t.cartan_symmetrized i j, add_comm]
  refine (D).toCartanDatum.isFiniteType_of_positive (x := fun i => t.pivotWord.count i) ?_ ?_
  · intro i
    by_contra! h
    have e : t.pivotWord.count i = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    have hn : ∑ j, t.cartan j i * (t.pivotWord.count j : ℤ) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases he : j = i
      · simp [he,e]
      exact mul_nonpos_of_nonpos_of_nonneg (t.cartan_nonpos j i he) (Int.natCast_nonneg _)
    rw [row] at hn
    omega
  · intro i
    change 0 < ∑ j, (t.cartan j i : ℚ) * (t.pivotWord.count j : ℚ)
    exact_mod_cast (show 0 < ∑ j, t.cartan j i * (t.pivotWord.count j : ℤ) by rw [row]; decide)

variable {t k} {X : t.TypeOneModules k} {a : Fin t.rank → ℕ} {x : X.obj.obj.V}
  (hx : GradedHighest a X.obj x) (cyc : ∀ u : X.obj.obj.V, ∃ r, X.obj.obj.ρ r x = u)
local notation "deg" => (fun i => (a i : ℤ))
local notation "ρ" => X.obj.obj.ρ

include hx in
theorem typeOne_negative_action (r : t.restricted k) :
    ∃ f ∈ rootPart (D) .neg, ρ f x = ρ r x := by
  let B : Subalgebra ℂ (t.restricted k) := {
    carrier := {f | ∃ c : ℂ, ρ f x = c • x}
    mul_mem' := by
      rintro u v ⟨c,hc⟩ ⟨d,hd⟩
      exact ⟨d*c,by rw [map_mul,Module.End.mul_apply,hd,map_smul,hc,smul_smul]⟩
    one_mem' := ⟨1,by simp⟩
    add_mem' := by
      rintro u v ⟨c,hc⟩ ⟨d,hd⟩
      exact ⟨c+d,by rw [map_add,LinearMap.add_apply,hc,hd,add_smul]⟩
    zero_mem' := ⟨0,by simp⟩
    algebraMap_mem' := fun c => ⟨c,by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have h : toralPart (D) ≤ B := by
    refine toralPart_le_of_shift (D) B (-deg) (fun i => ⟨_,hx.weight i⟩)
      (fun i => ⟨_,hx.weight.torusInv_apply i⟩) ?_
    exact fun i n => ⟨0,((X.property _ _ hx.proj).normalized i n).trans (zero_smul ℂ x).symm⟩
  exact hx.toBoundedHighest.toHighest.negative_of_toral (fun _ hu => h hu) r

include hx in
private theorem lower_word_degree (w : List (I × ℕ)) :
    ∃ d, X.obj.p.proj d (ρ (w.map (fun p => dp (D) .neg p.1 p.2)).prod x) = ρ (w.map (fun p => dp (D) .neg p.1 p.2)).prod x ∧
      t.signedLevel d ≤ (t.level a : ℤ) ∧
      t.height d + (w.map Prod.snd).sum ≤ t.height deg := by
  induction w with
  | nil => exact ⟨deg, by simp [hx.proj], by rw [t.signedLevel_cast], by simp⟩
  | cons p w ih =>
    obtain ⟨d,h,hl,hh⟩ := ih
    let δ := displacement (D) .neg p.1 p.2
    have e : δ = -(p.2 • t.cartan p.1) := by ext j; simp [δ, displacement_neg]
    refine ⟨d+δ,?_,?_,?_⟩
    · rw [List.map_cons,List.prod_cons,map_mul,Module.End.mul_apply]
      exact X.obj.proj_dp_of_proj h _ _ _
    · rw [e,map_add,map_neg,map_nsmul]
      exact (add_le_of_nonpos_right (neg_nonpos.mpr
        (nsmul_nonneg (t.signedLevel_simple p.1) p.2))).trans hl
    · rw [e,map_add,map_neg,map_nsmul,t.height_simple,nsmul_eq_mul,
        List.map_cons,List.sum_cons,Nat.cast_add]
      have hb : (p.2 : ℤ) ≤ (p.2 : ℤ) * (t.d p.1 * 2) := by
        have := t.d_pos p.1
        exact le_mul_of_one_le_right (by omega) (by omega)
      omega

include hx cyc

theorem typeOne_cyclic_bounded : BoundedAbove X (t.level a) := by
  intro i
  obtain ⟨r,hr⟩ := cyc (X.obj.p.basis i)
  obtain ⟨f,hf,e⟩ := typeOne_negative_action hx r
  by_contra! hi
  suffices X.obj.obj.eval x f ∈ LinearMap.ker (X.obj.p.proj (X.obj.p.degree i)) by
    rw [FiniteModuleRep.eval_apply,e,hr,LinearMap.mem_ker,WeightBasis.proj_basis,
      ite_eq_left rfl] at this
    exact X.obj.p.basis.ne_zero i this
  refine rootPart_map_le_of_words (D) .neg _ _ ?_ hf
  intro w _
  obtain ⟨d,hd,le,_⟩ := lower_word_degree hx w
  have hne : d ≠ X.obj.p.degree i := fun e => hi.not_ge (e ▸ le)
  have p := X.obj.p.projectors.apply_of_mem (b := d) ⟨_,hd⟩ (X.obj.p.degree i)
  rw [ite_eq_right hne] at p
  exact p

private theorem typeOne_height_lower (j : X.obj.Index) :
    -t.height (X.obj.p.degree j) ≤
      (Finset.univ.sup (fun b : Weight t (t.level a) => (t.height b.degree).toNat) : ℕ) := by
  let Y := Xᘁ
  have hy : BoundedAbove Y (t.level a) := (typeOne_cyclic_bounded hx cyc).dual
  let := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => t.height (Y.obj.p.degree i))
    ⟨j,Finset.mem_univ _⟩
  obtain ⟨b,hb,_⟩ := hy.highest_basis i (fun l => hi l (Finset.mem_univ l))
  have e := hi j (Finset.mem_univ _)
  rw [← hb] at e
  change t.height (-X.obj.p.degree j) ≤ _ at e
  rw [map_neg] at e
  have s := Finset.le_sup (f := fun b : Weight t (t.level a) => (t.height b.degree).toNat)
    (Finset.mem_univ b)
  omega

variable (t k)
omit hx cyc in
/-- Uniformity in the representation is essential here. The bound depends
only on the highest weight and the underlying root datum. -/
theorem typeOne_cyclic_dimension_bound (a : I → ℕ) :
    ∃ N : ℕ, ∀ (X : t.TypeOneModules k) (x : X.obj.obj.V), GradedHighest a X.obj x →
      (∀ u : X.obj.obj.V, ∃ r, X.obj.obj.ρ r x = u) → Module.finrank ℂ X.obj.obj.V ≤ N := by
  let m := Finset.univ.sup (fun b : Weight t (t.level a) => (t.height b.degree).toNat)
  let n := m + (t.height (fun i => (a i : ℤ))).toNat
  let W := (finite_dividedWords (ι := I) n).toFinset
  refine ⟨W.card,fun X x hx cyc => ?_⟩
  let T := X.obj.obj.eval x
  let g := fun w : List (I × ℕ) => T ((w.map (fun p => dp (D) .neg p.1 p.2)).prod)
  have span : Submodule.span ℂ (↑(W.image g) : Set X.obj.obj.V) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨r,hr⟩ := cyc y
    obtain ⟨f,hf,e⟩ := typeOne_negative_action hx r
    rw [← hr,← e]
    refine rootPart_map_le_of_words (D) .neg T _ ?_ hf
    intro w hw
    by_cases hn : (w.map Prod.snd).sum ≤ n
    · exact Submodule.subset_span (Finset.mem_image.mpr
        ⟨w,by rw [show W = _ from rfl, Set.Finite.mem_toFinset]; exact ⟨hw,hn⟩,rfl⟩)
    obtain ⟨d,h,_,hh⟩ := lower_word_degree hx w
    suffices g w = 0 by rw [show T _ = _ from this]; exact Submodule.zero_mem _
    by_contra ne
    obtain ⟨j,hj⟩ := degree_of_proj X h ne
    have b := typeOne_height_lower hx cyc j
    rw [hj] at b
    change -t.height d ≤ (m : ℤ) at b
    unfold n at hn
    omega
  have h := finrank_span_finset_le_card (R := ℂ) (W.image g)
  unfold Set.finrank at h
  rw [span,finrank_top] at h
  exact h.trans Finset.card_image_le

end CatLib.WZW.DynkinType
