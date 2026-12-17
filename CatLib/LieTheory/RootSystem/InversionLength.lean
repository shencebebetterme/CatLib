/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:59:17 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.ChamberOrbit
public import CatLib.LieTheory.RootSystem.Weights

/-! # Minimal simple words in the Weyl group

Use the exchange argument on the actual root permutation, without
assuming a Coxeter presentation for the group of linear transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory

open RootPairing Set
namespace WeylWord

variable {ι M N : Type*} [Fintype ι] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

local notation "s" => weylGroup.ofIdx P
local notation "π" => P.weylGroupToPerm
local notation "ℓ" => weylInversionCount P b

/-- Evaluate a word whose letters are chosen from the simple roots of `b`. -/
def eval (l : List b.support) : P.weylGroup := (l.map (fun i => s i)).prod

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
@[simp] theorem eval_nil : eval b [] = 1 := rfl
omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
@[simp] theorem eval_cons (j : b.support) (l : List b.support) :
    eval b (j :: l) = s j * eval b l := rfl

/-- The simple reflections generate every element, including the empty word. -/
theorem exists_word (w : P.weylGroup) : ∃ l, eval b l = w := by
  have hw : w.val ∈ Subgroup.closure (RootPairing.Equiv.reflection P '' (b.support : Set ι)) :=
    (closure_simpleReflections_eq_weylGroup P b).ge w.property
  suffices ∃ l, (eval b l).val = w.val from
    this.imp fun _ h => Subtype.ext h
  apply Subgroup.closure_induction_left (p := fun g _ => ∃ l, (eval b l).val = g)
    ⟨[],rfl⟩ _ _ hw
  · rintro _ ⟨i,hi,rfl⟩ _ _ ⟨l,rfl⟩
    exact ⟨⟨i,hi⟩ :: l,rfl⟩
  · rintro _ ⟨i,hi,rfl⟩ _ _ ⟨l,rfl⟩
    rw [RootPairing.Equiv.reflection_inv]
    exact ⟨⟨i,hi⟩ :: l,rfl⟩

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem cancel (i : ι) : (s i)⁻¹ = s i :=
  Subtype.ext (RootPairing.Equiv.reflection_inv P i)

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem conj (i j : ι) : s j * s (P.reflectionPerm j i) = s i * s j := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective
  ext x
  change P.reflection j (P.reflection (P.reflectionPerm j i) x) =
    P.reflection i (P.reflection j x)
  have h := (RootPairing.Equiv.reflection P j).weightEquiv_reflection (P.reflectionPerm j i) x
  simpa using h

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem not_pos_self {i : ι} (hi : i ∈ b.support) :
    ¬ b.IsPos (P.reflectionPerm i i) := by
  exact mt (Base.IsPos.neg_iff_not b i).mp (not_not.mpr (b.isPos_of_mem_support hi))

/-- If the inverse word sends a positive root to a negative root, multiplying
by the associated reflection deletes one letter of the word. -/
theorem exchange (l : List b.support) {i : ι} (hi : b.IsPos i)
    (hne : ¬ b.IsPos (π (eval b l)⁻¹ i)) :
    ∃ l', eval b l' = s i * eval b l ∧ l'.length + 1 = l.length := by
  induction l generalizing i with
  | nil => exact (hne (by simpa using hi)).elim
  | cons j l ih =>
    rw [eval_cons, mul_inv_rev, cancel, map_mul, Equiv.Perm.mul_apply] at hne
    by_cases hij : i = j.val
    · subst i
      refine ⟨l, ?_, rfl⟩
      rw [eval_cons, ← mul_assoc, show s j * s j = 1 by
        nth_rw 1 [← cancel (P := P) j.val]; exact inv_mul_cancel _, one_mul]
    · obtain ⟨l',h',hlen⟩ := ih (hi.reflectionPerm j.property hij) hne
      refine ⟨j :: l', ?_, by simp [hlen]⟩
      rw [eval_cons, eval_cons, h', ← mul_assoc, conj, mul_assoc]

private theorem inversion_subset (j : b.support) (w : P.weylGroup) :
    {i | b.IsPos i ∧ ¬ b.IsPos (π (s j * w) i)} ⊆
      insert (π w⁻¹ j) {i | b.IsPos i ∧ ¬ b.IsPos (π w i)} := by
  rintro i ⟨hi, hn⟩
  by_cases e : π w i = j
  · left
    rw [← e, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · right
    refine ⟨hi, fun h => hn ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply]
    exact h.reflectionPerm j.property e

/-- Prepending a simple reflection increases length when its preimage is positive. -/
theorem length_add (j : b.support) (w : P.weylGroup) (h : b.IsPos (π w⁻¹ j)) :
    ℓ (s j * w) = ℓ w + 1 := by
  let I := {i | b.IsPos i ∧ ¬ b.IsPos (π w i)}
  have back : π w (π w⁻¹ j) = j := by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hI : π w⁻¹ j ∉ I := fun h => h.2 (back.symm ▸ b.isPos_of_mem_support j.property)
  unfold weylInversionCount
  rw [← ncard_insert_of_notMem hI]
  apply congrArg Set.ncard
  apply Subset.antisymm (inversion_subset b j w)
  rintro i (he | ⟨hi, hn⟩)
  · subst i
    refine ⟨h, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, back]
    exact not_pos_self b j.property
  · refine ⟨hi, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply]
    change ¬ b.IsPos (P.reflectionPerm j (π w i))
    intro hp
    by_cases he : P.reflectionPerm j (π w i) = j
    · have ee := congrArg (P.reflectionPerm j) he
      rw [P.reflectionPerm_self] at ee
      have en : i = π w⁻¹ (P.reflectionPerm j j) := by rw [← ee, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      have hz : P.root i = -P.root (π w⁻¹ j) := by
        rw [en, ← P.weylGroup_apply_root, ← P.weylGroup_apply_root,
          P.root_reflectionPerm, P.reflection_apply_self, smul_neg]
      have ht : b.height i = -b.height (π w⁻¹ j) := by
        have heq : i = P.reflectionPerm (π w⁻¹ j) (π w⁻¹ j) :=
          P.root.injective (by rw [hz, P.root_reflectionPerm, P.reflection_apply_self])
        rw [heq]; exact b.height_reflectionPerm_self _
      rw [Base.isPos_iff] at hi h
      omega
    · exact hn (by simpa using hp.reflectionPerm j.property he)

/-- Every word has at least as many letters as its value has inversions. -/
theorem inversion_le_length (l : List b.support) : ℓ (eval b l) ≤ l.length := by
  induction l with
  | nil => simp [weylInversionCount]
  | cons j l ih =>
    rw [eval_cons, List.length_cons]
    exact (Set.ncard_le_ncard (inversion_subset b j _)).trans
      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ih))

private theorem ascends {j : b.support} {l : List b.support}
    (h : ∀ a, eval b a = eval b (j :: l) → (j :: l).length ≤ a.length) :
    b.IsPos (π (eval b l)⁻¹ j) := by
  by_contra hn
  obtain ⟨u, he, hu⟩ := exchange b l (b.isPos_of_mem_support j.property) hn
  have hle := h u he
  rw [List.length_cons] at hle
  omega

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem tail_min {j : b.support} {l : List b.support}
    (h : ∀ a, eval b a = eval b (j :: l) → (j :: l).length ≤ a.length) :
    ∀ a, eval b a = eval b l → l.length ≤ a.length := by
  intro a he
  exact Nat.le_of_succ_le_succ (h (j :: a) (by rw [eval_cons, he, eval_cons]))

/-- The minimum is attained, and the inversion count is the minimum. -/
theorem shortest (w : P.weylGroup) : ∃ l, eval b l = w ∧ l.length = ℓ w := by
  classical
  have ex : ∃ d, ∃ l, eval b l = w ∧ l.length = d := by
    obtain ⟨l,hl⟩ := exists_word b w
    exact ⟨_,l,hl,rfl⟩
  obtain ⟨l,he,hl⟩ := Nat.find_spec ex
  refine ⟨l, he, ?_⟩
  have h : ∀ a, eval b a = eval b l → l.length ≤ a.length :=
    fun a ha => hl.symm ▸ Nat.find_min' ex ⟨a,ha.trans he,rfl⟩
  rw [← he]
  clear he hl ex w
  induction l with
  | nil => simp [weylInversionCount]
  | cons j l ih =>
    rw [eval_cons, length_add b j _ (ascends b h), List.length_cons, ih (tail_min b h)]

/-- An element preserving the positive system is the identity. -/
theorem eq_one (w : P.weylGroup) (h : ∀ i, b.IsPos i → b.IsPos (π w i)) : w = 1 := by
  obtain ⟨l,he,hl⟩ := shortest b w
  have hem : {i | b.IsPos i ∧ ¬ b.IsPos (π w i)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => hi.2 (h i hi.1)
  rw [weylInversionCount, hem, Set.ncard_empty] at hl
  rw [← he, List.length_eq_zero_iff.mp hl, eval_nil]

variable [P.IsRootSystem]

omit [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] in
/-- Root and coroot tests have the same sign for the invariant positive form. -/
theorem sign_pair (x : M) (i : ι) :
    (0 < (P.posRootForm ℝ).form x (P.root i) ↔ 0 < P.coroot' i x) ∧
    (0 ≤ (P.posRootForm ℝ).form x (P.root i) ↔ 0 ≤ P.coroot' i x) := by
  let B := P.posRootForm ℝ
  have scale : 2 * B.form x (P.root i) = P.coroot' i x * B.form (P.root i) (P.root i) := by
    rw [two_mul, ← eq_sub_iff_add_eq]
    nth_rw 1 [← B.isOrthogonal_reflection i]
    rw [P.reflection_apply, P.reflection_apply_self, LinearMap.map_sub₂,
      LinearMap.map_smul₂, smul_eq_mul, map_neg, map_neg, mul_neg, neg_sub_neg]
  have pos : 0 < B.form (P.root i) (P.root i) := by
    obtain ⟨a, ha, he⟩ := B.exists_pos_eq i
    simpa using he ▸ ha
  exact ⟨by rw [← mul_pos_iff_of_pos_left (show (0:ℝ)<2 by norm_num), scale,
    mul_pos_iff_of_pos_right pos], by rw [← mul_nonneg_iff_of_pos_left (show (0:ℝ)<2 by norm_num),
    scale, mul_nonneg_iff_of_pos_right pos]⟩

omit [P.IsReduced] [P.IsRootSystem] in
/-- It suffices to test the closed chamber inequalities on simple coroots. -/
theorem nonneg_of_dominant {x : M} (h : ∀ i ∈ b.support, 0 ≤ P.coroot' i x)
    {i : ι} (hi : b.IsPos i) : 0 ≤ P.coroot' i x := by
  rw [← (sign_pair (P := P) x i).2]
  have base (j) (hj : j ∈ b.support) := (sign_pair (P := P) x j).2.mpr (h j hj)
  exact hi.induction_on_add base (fun j k l e hj hk => by
    rw [e, map_add]; exact add_nonneg hj (base k hk))

omit [P.IsRootSystem] in
/-- The Weyl vector lies in the positive chamber. -/
theorem rho_pos {i : ι} (hi : b.IsPos i) : 0 < P.coroot' i (weylVector P b) := by
  rw [← (sign_pair (P := P) _ i).1]
  have base (j) (hj : j ∈ b.support) := (sign_pair (P := P) (weylVector P b) j).1.mpr
    (by rw [coroot_weylVector P b hj]; exact zero_lt_one)
  exact hi.induction_on_add base (fun j k l e hj hk => by
    rw [e, map_add]; exact add_pos hj (base k hk))

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] in
/-- Pulling back a coroot is equivalent to acting on the weight. -/
theorem back_coroot (w : P.weylGroup) (i : ι) (x : M) :
    P.coroot' (π w⁻¹ i) x = P.coroot' i (w • x) := by
  have h : P.coroot' (π w⁻¹ i) (w⁻¹ • (w • x)) = P.coroot' i (w • x) :=
    (w⁻¹).val.coroot'_weightEquiv i _
  rwa [inv_smul_smul] at h

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] in
/-- Reflecting a coroot through itself reverses its sign. -/
theorem neg_coroot (x : M) (i : ι) :
    P.coroot' (P.reflectionPerm i i) x = -P.coroot' i x := by
  have e : P.coroot' (P.reflectionPerm i i) x = P.coroot' i (s i • x) := by
    have h := back_coroot (s i) i x
    rw [cancel] at h
    exact h
  rw [e, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul, P.reflection_apply,
    map_sub, map_smul, P.coroot_root_two, smul_eq_mul]
  ring

omit [P.IsRootSystem] in
/-- Coroot signs at the Weyl vector recover the chosen positive roots. -/
theorem rho_sign (i : ι) : (b.IsPos i ↔ 0 < P.coroot' i (weylVector P b)) ∧
    (¬ b.IsPos i ↔ P.coroot' i (weylVector P b) < 0) := by
  by_cases hi : b.IsPos i
  · have h := rho_pos b hi
    exact ⟨iff_of_true hi h, iff_of_false (not_not.mpr hi) h.not_gt⟩
  · have h : 0 < P.coroot' (P.reflectionPerm i i) (weylVector P b) :=
      rho_pos b ((Base.IsPos.neg_iff_not b i).mpr hi)
    rw [neg_coroot, neg_pos] at h
    exact ⟨iff_of_false hi h.not_gt, iff_of_true hi h⟩

omit [P.IsRootSystem] in
/-- Two points in the closed dominant chamber in one Weyl orbit coincide.
In a shortest word the first reflection must fix the target point. -/
theorem dominant_unique {x : M} (hx : ∀ i ∈ b.support, 0 ≤ P.coroot' i x)
    (w : P.weylGroup) (hy : ∀ i ∈ b.support, 0 ≤ P.coroot' i (w • x)) : w • x = x := by
  obtain ⟨l, rfl, hl⟩ := shortest b w
  have minl : ∀ a, eval b a = eval b l → l.length ≤ a.length := by
    intro a ha
    rw [hl, ← ha]
    exact inversion_le_length b a
  clear hl
  induction l with
  | nil => simp
  | cons j l ih =>
    have pos := nonneg_of_dominant b hx (ascends b minl)
    rw [back_coroot] at pos
    have le := hy j j.property
    rw [eval_cons, mul_smul, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      P.reflection_apply, map_sub, map_smul (P.coroot' j) (_ : ℝ), smul_eq_mul, P.coroot_root_two] at le
    have he : P.coroot' j (eval b l • x) = 0 := by linarith
    have fix : eval b (j :: l) • x = eval b l • x := by
      rw [eval_cons, mul_smul, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        P.reflection_apply, he, zero_smul, sub_zero]
    rw [fix] at hy ⊢
    exact ih hy (tail_min b minl)

/-- Each orbit meets the closed dominant chamber in exactly one point. -/
theorem fundamental_domain (x : M) :
    ∃! y : M, (∃ w : P.weylGroup, w • x = y) ∧ ∀ i ∈ b.support, 0 ≤ P.coroot' i y := by
  obtain ⟨w, hw⟩ := exists_weylGroup_weak_sign P x (weylVector P b)
  have h : ∀ i ∈ b.support, 0 ≤ P.coroot' i (w • x) :=
    fun i hi => by simpa [coroot_weylVector P b hi] using hw i
  refine ⟨_, ⟨⟨w,rfl⟩,h⟩, ?_⟩
  rintro _ ⟨⟨u,rfl⟩,hu⟩
  simpa [mul_smul] using dominant_unique b h (u*w⁻¹) (by simpa [mul_smul] using hu)

variable [FiniteDimensional ℝ M]

omit [P.IsRootSystem] [FiniteDimensional ℝ M] in
/-- No coroot vanishes at the Weyl vector. -/
theorem regular_rho : ∀ i, P.coroot' i (weylVector P b) ≠ 0 := by
  intro i
  by_cases hi : b.IsPos i
  · exact ((rho_sign b i).1.mp hi).ne'
  · exact ((rho_sign b i).2.mp hi).ne

omit [P.IsRootSystem] in
private theorem unique_from_positive (w v : P.weylGroup)
    (h : weylChamberAt P (w • weylVector P b) = weylChamberAt P (v • weylVector P b)) :
    w = v := by
  have he := (weylChamberAt_eq_iff_positiveRoots_eq P
    (weylGroup_regular P (regular_rho b) w) (weylGroup_regular P (regular_rho b) v)).mp h
  symm
  apply inv_mul_eq_one.mp
  apply eq_one b
  intro i hi
  have ht : 0 < P.coroot' (π w i) (w • weylVector P b) := by
    rw [show P.coroot' (π w i) (w • weylVector P b) = _ from w.val.coroot'_weightEquiv i _]
    exact rho_pos b hi
  rw [(rho_sign b _).1, map_mul, Equiv.Perm.mul_apply, back_coroot]
  exact (Set.ext_iff.mp he _).mp ht

include b in
/-- Simple transitivity on chambers, with both chambers specified by regular vectors. -/
theorem unique_chamber_transporter (x y : M) (hx : ∀ i, P.coroot' i x ≠ 0)
    (hy : ∀ i, P.coroot' i y ≠ 0) :
    ∃! w : P.weylGroup, (fun z : M => w • z) '' weylChamberAt P x = weylChamberAt P y := by
  obtain ⟨w,hw⟩ := weylGroup_transitive_chambers P hx hy
  refine ⟨w,hw,fun v hv => ?_⟩
  obtain ⟨u,hu⟩ := weylGroup_transitive_chambers P (regular_rho b) hx
  rw [← hu, Set.image_image] at hv hw
  apply mul_right_cancel (b := u)
  apply unique_from_positive b
  rw [← weylGroup_chamber_image P (regular_rho b), ← weylGroup_chamber_image P (regular_rho b)]
  simpa only [mul_smul] using hv.trans hw.symm

/-- The element carrying the positive chamber to its opposite inverts every
positive root and strictly maximizes simple-reflection length. -/
theorem longest :
    ∃ w : P.weylGroup,
      (fun z : M => w • z) '' weylChamberAt P (weylVector P b) =
        weylChamberAt P (-weylVector P b) ∧
      ℓ w = {i | b.IsPos i}.ncard ∧ ∀ v : P.weylGroup, v ≠ w → ℓ v < ℓ w := by
  have hp := regular_rho b
  have hn : ∀ i, P.coroot' i (-weylVector P b) ≠ 0 := by simpa using hp
  obtain ⟨w,hw⟩ := weylGroup_transitive_chambers P hp hn
  refine ⟨w,hw,?_⟩
  rw [weylGroup_chamber_image P hp] at hw
  have hc := (weylChamberAt_eq_iff_positiveRoots_eq P (weylGroup_regular P hp w) hn).mp hw
  have sign (i) : b.IsPos i ↔ ¬ b.IsPos (π w i) := by
    have hh : 0 < P.coroot' (π w i) (w • weylVector P b) ↔
        0 < P.coroot' (π w i) (-weylVector P b) := Set.ext_iff.mp hc _
    rw [show P.coroot' (π w i) (w • weylVector P b) = _ from w.val.coroot'_weightEquiv i _,
      map_neg, neg_pos, ← (rho_sign b i).1, ← (rho_sign b _).2] at hh
    exact hh
  have he : ℓ w = {i | b.IsPos i}.ncard := by
    unfold weylInversionCount
    congr 1
    exact Set.ext fun i => ⟨And.left, fun hi => ⟨hi,(sign i).mp hi⟩⟩
  refine ⟨he, fun v hv => ?_⟩
  rw [he]
  by_contra! hle
  have eq : {i | b.IsPos i ∧ ¬ b.IsPos (π v i)} = {i | b.IsPos i} :=
    Set.eq_of_subset_of_ncard_le (fun _ h => h.1) hle
  apply hv
  symm
  apply inv_mul_eq_one.mp
  apply eq_one b
  intro i hi
  rw [map_mul, Equiv.Perm.mul_apply, sign, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  exact (show b.IsPos i ∧ ¬ b.IsPos (π v i) from (Set.ext_iff.mp eq _).mpr hi).2

end WeylWord
end CatLib.LieTheory
