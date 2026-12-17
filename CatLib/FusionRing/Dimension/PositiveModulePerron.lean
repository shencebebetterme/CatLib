/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Dimension.FusionFPDimension

/-! # Irreducible positive modules over a fusion ring (EGNO §3.4) -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped Classical
namespace CatLib.PositiveModuleBasis
variable {ι A κ M : Type*} [Ring A] [Fintype ι] [AddCommGroup M] [Module A M]
variable {B : PositiveBasis ι A} (N : PositiveModuleBasis B κ M)

private def coeff (a : A) (j k : κ) : ℤ := N.basis.repr (a • N.basis j) k

private theorem coeff_expand (a : A) (j k : κ) :
    N.coeff a j k = ∑ i, B.basis.repr a i * N.coeff (B.basis i) j k := by
  let act : A →+ M := ⟨⟨fun x => x • N.basis j, zero_smul A _⟩, fun a b => add_smul a b _⟩
  let L : A →ₗ[ℤ] ℤ := (N.basis.coord k).comp act.toIntLinearMap
  change L a = ∑ i, B.basis.repr a i * L (B.basis i)
  conv => lhs; rw [← B.basis.sum_repr a, map_sum]
  simp_rw [LinearMap.map_smul, smul_eq_mul]

omit [Fintype ι] in
private theorem coeff_product (a b : A) (j k : κ) :
    N.coeff (a * b) j k =
      ∑ t ∈ (N.basis.repr (b • N.basis j)).support,
        N.coeff b j t * N.coeff a t k := by
  let L : M →ₗ[ℤ] ℤ := (N.basis.coord k).comp (Module.toModuleEnd ℤ M a)
  change N.basis.coord k ((a * b) • N.basis j) = _
  rw [mul_smul]
  change L (b • N.basis j) = _
  conv => lhs; rw [← N.basis.linearCombination_repr (b • N.basis j),
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- Irreducibility implies that for each pair of module basis indices a single
ring basis element connects the two. The module basis may initially be infinite. -/
theorem exists_action_coeff (irr : N.IsIrreducible) (j k : κ) :
    ∃ i, N.basis.repr (B.basis i • N.basis j) k ≠ 0 := by
  let s : Set κ := {k | ∃ i, N.coeff (B.basis i) j k ≠ 0}
  have extract (a : A) {k : κ} (nz : N.coeff a j k ≠ 0) : k ∈ s := by
    by_contra h
    have vanish (i : ι) : N.coeff (B.basis i) j k = 0 := by
      by_contra hn
      exact h ⟨i, hn⟩
    exact nz (by rw [N.coeff_expand]; simp [vanish])
  have reach : s = Set.univ := by
    apply irr s ⟨j, extract 1 (by simp [coeff])⟩
    rintro i t ⟨b, hb⟩ k hk
    apply extract (B.basis i * B.basis b)
    apply ne_of_gt
    rw [N.coeff_product]
    have ht : t ∈ (N.basis.repr (B.basis b • N.basis j)).support := Finsupp.mem_support_iff.mpr hb
    exact sum_pos' (fun l _ => mul_nonneg (N.smul_nonneg b j l) (N.smul_nonneg i l k))
      ⟨t, ht, mul_pos (lt_of_le_of_ne (N.smul_nonneg b j t) (Ne.symm hb))
        (lt_of_le_of_ne (N.smul_nonneg i t k) (Ne.symm hk))⟩
  exact (show k ∈ s by rw [reach]; trivial)

/-- Every irreducible positive module over a finite-rank positive ring itself has finite rank. -/
theorem finite_of_irreducible (irr : N.IsIrreducible) : Finite κ := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl _ => infer_instance
  | inr h =>
    let j := h.some
    let S := univ.biUnion (fun i : ι => (N.basis.repr (B.basis i • N.basis j)).support)
    have hs (k : κ) : k ∈ S := by
      obtain ⟨i, hi⟩ := N.exists_action_coeff irr j k
      exact mem_biUnion.mpr ⟨i, mem_univ _, Finsupp.mem_support_iff.mpr hi⟩
    exact Finite.of_injective (fun k => (⟨k, hs k⟩ : S)) (fun _ _ h => congrArg Subtype.val h)

variable [Fintype κ]

/-- Real action matrices of a positive module in its given basis. -/
def actionMatrix : A →+* Matrix κ κ ℝ :=
  (Int.castRingHom ℝ).mapMatrix.comp ((LinearMap.toMatrixAlgEquiv N.basis).toRingHom.comp (Module.toModuleEnd ℤ M))

omit [Fintype ι] in
private theorem action_entry (a : A) (k j : κ) :
    N.actionMatrix a k j = (N.coeff a j k : ℝ) := by
  change (((LinearMap.toMatrix N.basis N.basis (Module.toModuleEnd ℤ M a)) k j : ℤ) : ℝ) = _
  rw [LinearMap.toMatrix_apply]
  rfl

private theorem expand_action (a : A) :
    N.actionMatrix a = ∑ i, (B.basis.repr a i : ℝ) • N.actionMatrix (B.basis i) := by
  conv => lhs; rw [← B.basis.sum_repr a, map_sum]
  apply sum_congr rfl
  intro i _
  rw [show N.actionMatrix (B.basis.repr a i • B.basis i) = B.basis.repr a i • N.actionMatrix (B.basis i) from
    N.actionMatrix.toAddMonoidHom.map_zsmul _ _]
  ext k j
  simp only [Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul]

private def weightedAction (d : ι → ℝ) : Matrix κ κ ℝ :=
  ∑ i, d i • N.actionMatrix (B.basis i)

private theorem weightedAction_pos (irr : N.IsIrreducible) {d : ι → ℝ}
    (pos : ∀ i, 0 < d i) (k j : κ) : 0 < N.weightedAction d k j := by
  rw [weightedAction, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, action_entry]
  obtain ⟨i, hi⟩ := N.exists_action_coeff irr j k
  exact sum_pos' (fun i _ => mul_nonneg (pos i).le (by exact_mod_cast N.smul_nonneg i j k))
    ⟨i, mem_univ _, mul_pos (pos i) (by exact_mod_cast lt_of_le_of_ne (N.smul_nonneg i j k) (Ne.symm hi))⟩

private theorem mul_weightedAction {d : ι → ℝ} (reg : B.IsRegularElement d) (a : A) :
    N.actionMatrix a * N.weightedAction d = B.fpDim a • N.weightedAction d := by
  rw [weightedAction, mul_sum, smul_sum]
  calc
    _ = ∑ i, ∑ j, ((B.basis.repr (a * B.basis i) j : ℝ) * d i) • N.actionMatrix (B.basis j) := by
      apply sum_congr rfl
      intro i _
      rw [Matrix.mul_smul, ← map_mul, N.expand_action (a * B.basis i), smul_sum]
      apply sum_congr rfl
      intro j _
      rw [smul_smul, mul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_smul, (reg.2 a j).1, smul_smul]

/-- EGNO 3.4.4. In an irreducible nonzero positive module, a strictly positive
common eigenvector exists with eigencharacter FPdim. Every positive common eigenvector,
even with unspecified eigenvalues, is a positive scalar multiple of it. -/
theorem exists_unique_positive_regular [Nonempty κ] (hu : B.IsUnital) (ht : B.IsTransitive)
    (irr : N.IsIrreducible) :
    ∃ r : N.RegularElement, ∀ v : κ → ℝ, (∀ k, 0 < v k) →
      (∀ a : A, ∃ t : ℝ, N.actionMatrix a *ᵥ v = t • v) →
      ∃ c : ℝ, 0 < c ∧ v = c • r.dim := by
  obtain ⟨d, dp, dr, _⟩ := B.exists_unique_complex_regular hu ht
  let j : κ := Classical.arbitrary κ
  let R := N.weightedAction d
  let w (k : κ) := R k j
  have wp (k : κ) : 0 < w k := N.weightedAction_pos irr dp k j
  have we (a : A) : N.actionMatrix a *ᵥ w = B.fpDim a • w := funext fun k =>
    congrArg (fun m : Matrix κ κ ℝ => m k j) (N.mul_weightedAction dr a)
  let r : N.RegularElement := {
    dim := w
    nonzero := fun h => (wp j).ne' (congrFun h j)
    positive := wp
    action a k := by simpa [Matrix.mulVec, dotProduct, action_entry, coeff] using congrFun (we a) k }
  refine ⟨r, fun v vp common => ?_⟩
  let s := ∑ i, B.basis i
  let S := N.actionMatrix s
  have sp (k l : κ) : 0 < S k l := by
    change 0 < N.actionMatrix (∑ i, B.basis i) k l
    rw [map_sum, Matrix.sum_apply]
    simp only [action_entry]
    obtain ⟨i, hi⟩ := N.exists_action_coeff irr l k
    exact sum_pos' (fun b _ => by exact_mod_cast N.smul_nonneg b l k)
      ⟨i, mem_univ _, by exact_mod_cast lt_of_le_of_ne (N.smul_nonneg i l k) (Ne.symm hi)⟩
  obtain ⟨t, ev⟩ := common s
  obtain ⟨root, _, _, _, _, unique⟩ := perronFrobenius S (fun k l => (sp k l).le)
  have eq := (unique t v vp ev).trans (unique (B.fpDim s) w wp (we s)).symm
  obtain ⟨c, hc⟩ := PositiveMatrix.eigenvector_proportional S sp wp (we s) (eq ▸ ev)
  exact ⟨c, pos_of_mul_pos_left ((hc j) ▸ vp j) (wp j).le, funext hc⟩

/-- An explicit uniform bound for the rank and action coefficients of all
irreducible positive modules over this positive ring. -/
def tableBound (B : PositiveBasis ι A) : ℕ :=
  let s := ∑ i, B.basis i
  (∑ i, (B.basis.repr (s * s) i).natAbs) ^ 2

/-- A finite type containing the tables of all irreducible positive modules
of the given ring, after numbering the module basis. -/
abbrev BoundedActionTable (B : PositiveBasis ι A) :=
  (r : Fin (tableBound B + 1)) × (ι → Matrix (Fin r.val) (Fin r.val) (Fin (tableBound B + 1)))

private theorem action_bounds (irr : N.IsIrreducible) :
    Fintype.card κ ≤ tableBound B ∧ ∀ i j k, N.coeff (B.basis i) j k ≤ (tableBound B : ℤ) := by
  classical
  let s := ∑ i, B.basis i
  let n : ℕ := ∑ i, (B.basis.repr (s * s) i).natAbs
  let F : A →+* Matrix κ κ ℤ :=
    (LinearMap.toMatrixAlgEquiv N.basis).toRingHom.comp (Module.toModuleEnd ℤ M)
  have entry (a : A) (k j : κ) : F a k j = N.coeff a j k := by
    change LinearMap.toMatrix N.basis N.basis (Module.toModuleEnd ℤ M a) k j = _
    rw [LinearMap.toMatrix_apply]; rfl
  let P := F s
  have psum (k j : κ) : P k j = ∑ i, N.coeff (B.basis i) j k := by
    change F (∑ i, B.basis i) k j = _
    rw [map_sum, Matrix.sum_apply]; simp_rw [entry]
  have pos (k j : κ) : 1 ≤ P k j := by
    rw [psum]
    obtain ⟨i, hi⟩ := N.exists_action_coeff irr j k
    exact sum_pos' (fun b _ => N.smul_nonneg b j k)
      ⟨i, mem_univ _, lt_of_le_of_ne (N.smul_nonneg i j k) (Ne.symm hi)⟩
  have bound (i : ι) : B.basis.repr (s * s) i ≤ (n : ℤ) := by
    have h := single_le_sum (s := (univ : Finset ι)) (fun k _ => Nat.zero_le (B.basis.repr (s * s) k).natAbs) (mem_univ i)
    exact Int.le_natAbs.trans (by exact_mod_cast h)
  have p2 (k j : κ) : (P * P) k j ≤ n * P k j := calc
    (P * P) k j = N.coeff (s*s) j k := by rw [show P * P = F (s*s) from (map_mul ..).symm, entry]
    _ = _ := N.coeff_expand (s*s) j k
    _ ≤ ∑ i, (n : ℤ) * N.coeff (B.basis i) j k :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (bound i) (N.smul_nonneg i j k)
    _ = _ := by rw [← mul_sum, psum]
  have term (j k : κ) : P j k * P k j ≤ (P * P) j j := by
    rw [Matrix.mul_apply]
    exact single_le_sum (f := fun t => P j t * P t j) (fun t _ => mul_nonneg (zero_le_one.trans (pos j t)) (zero_le_one.trans (pos t j))) (mem_univ k)
  have diag (j : κ) : P j j ≤ n := le_of_mul_le_mul_right ((term j j).trans (p2 j j)) (by linarith [pos j j])
  have diag2 (j : κ) : (P * P) j j ≤ (tableBound B : ℤ) := by
    change _ ≤ ((n ^ 2 : ℕ) : ℤ)
    rw [Nat.cast_pow, sq]
    exact (p2 j j).trans (mul_le_mul_of_nonneg_left (diag j) (by positivity))
  constructor
  · cases isEmpty_or_nonempty κ with
    | inl _ => simp
    | inr h =>
      let j := h.some
      have hsum : ∑ _k : κ, (1 : ℤ) ≤ (P * P) j j :=
        sum_le_sum fun k _ => one_le_mul_of_one_le_of_one_le (pos j k) (pos k j)
      exact_mod_cast (show (Fintype.card κ : ℤ) ≤ tableBound B by simpa using hsum.trans (diag2 j))
  · intro i j k
    calc
      _ ≤ P k j := by rw [psum]; exact single_le_sum (fun t _ => N.smul_nonneg t j k) (mem_univ i)
      _ ≤ P j k * P k j := le_mul_of_one_le_left (by linarith [pos k j]) (pos j k)
      _ ≤ _ := (term j k).trans (diag2 j)

omit [Fintype κ] in
/-- EGNO 3.4.6. Every irreducible positive module over a finite-rank positive
ring admits one of a finite set of integral action tables. -/
theorem exists_bounded_action_table (irr : N.IsIrreducible) :
    ∃ T : BoundedActionTable B, ∃ e : κ ≃ Fin T.1.val,
      ∀ i j k, N.basis.repr (B.basis i • N.basis j) k = ((T.2 i (e k) (e j)).val : ℤ) := by
  let := N.finite_of_irreducible irr
  let := Fintype.ofFinite κ
  obtain ⟨rank, bound⟩ := N.action_bounds irr
  let r : Fin (tableBound B + 1) := ⟨Fintype.card κ, Nat.lt_succ_of_le rank⟩
  let e := Fintype.equivFin κ
  let entry (i : ι) (k j : κ) : Fin (tableBound B + 1) :=
    ⟨(N.coeff (B.basis i) j k).toNat, Nat.lt_succ_of_le ((Int.toNat_le).mpr (bound i j k))⟩
  refine ⟨⟨r, fun i k j => entry i (e.symm k) (e.symm j)⟩, e, fun i j k => ?_⟩
  simpa [entry, coeff] using (Int.toNat_of_nonneg (N.smul_nonneg i j k)).symm

omit [Fintype κ] in
/-- Identifying the action tables by a permutation of the module bases gives
a basis-preserving linear equivalence over the original ring. -/
theorem based_equiv_of_coefficients {L Q : Type*} [AddCommGroup Q] [Module A Q]
    (N' : PositiveModuleBasis B L Q) (e : κ ≃ L)
    (h : ∀ i j k, N.basis.repr (B.basis i • N.basis j) k =
      N'.basis.repr (B.basis i • N'.basis (e j)) (e k)) :
    ∃ f : M ≃ₗ[A] Q, ∀ j, f (N.basis j) = N'.basis (e j) := by
  let T := N.basis.equiv N'.basis e
  have tr (x : M) (k : κ) : N'.basis.repr (T x) (e k) = N.basis.repr x k := by
    have eq := congrArg (fun v : κ →₀ ℤ => v k) ((N'.basis.reindex e.symm).repr.apply_symm_apply (N.basis.repr x))
    change (N'.basis.reindex e.symm).repr (T x) k = _ at eq
    simpa only [Module.Basis.repr_reindex_apply, Equiv.symm_symm] using eq
  have comm (a : A) : T.toLinearMap.comp (Module.toModuleEnd ℤ M a) =
      (Module.toModuleEnd ℤ Q a).comp T.toLinearMap := by
    apply N.basis.ext
    intro j
    change T (a • N.basis j) = a • T (N.basis j)
    rw [show T (N.basis j) = _ from Module.Basis.equiv_apply ..]
    apply N'.basis.ext_elem
    intro l
    obtain ⟨k, rfl⟩ := e.surjective l
    rw [tr]
    change N.coeff a j k = N'.coeff a (e j) (e k)
    rw [N.coeff_expand, N'.coeff_expand]
    exact sum_congr rfl fun i _ => congrArg (_ * ·) (h i j k)
  let f : M ≃ₗ[A] Q := { T.toAddEquiv with
    map_smul' := fun a x => DFunLike.congr_fun (comm a) x }
  exact ⟨f, fun j => Module.Basis.equiv_apply ..⟩

/-- The number of possible tables for a fixed ring is finite, including when the
basis indices of the modules range over arbitrary types. -/
theorem finite_action_tables (B : PositiveBasis ι A) : Finite (BoundedActionTable B) := by
  unfold BoundedActionTable
  infer_instance

omit [Fintype κ] in
/-- Two realizations of a single table represent the same based module. -/
theorem based_equiv_of_same_table {L Q : Type*} [AddCommGroup Q] [Module A Q]
    (N' : PositiveModuleBasis B L Q) (T : BoundedActionTable B)
    (e : κ ≃ Fin T.1.val) (e' : L ≃ Fin T.1.val)
    (h : ∀ i j k, N.basis.repr (B.basis i • N.basis j) k = ((T.2 i (e k) (e j)).val : ℤ))
    (h' : ∀ i j k, N'.basis.repr (B.basis i • N'.basis j) k = ((T.2 i (e' k) (e' j)).val : ℤ)) :
    ∃ f : M ≃ₗ[A] Q, ∀ j, f (N.basis j) = N'.basis (e'.symm (e j)) := by
  apply N.based_equiv_of_coefficients N' (e.trans e'.symm)
  intro i j k
  simp [h, h']

end CatLib.PositiveModuleBasis
