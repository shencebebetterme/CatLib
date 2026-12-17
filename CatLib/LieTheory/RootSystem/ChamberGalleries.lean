/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:04:06 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.InversionLength
public import CatLib.LieTheory.RootSystem.ChamberWalls
public import CatLib.LieTheory.RootSystem.DominantOrbit

/-! # Dominant integral weights, walls and galleries -/

@[expose] public section
namespace CatLib.LieTheory
open RootPairing Set WeylWord

variable {ι M N : Type*} [Fintype ι] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
/-- Testing integrality on simple coroots suffices because these generate
the whole coroot lattice over the integers. -/
theorem dominant_iff_integral_nonneg (x : M) :
    IsDominantIntegralWeight P b x ↔
      x ∈ integralWeights P ∧ ∀ i ∈ b.support, 0 ≤ P.coroot' i x := by
  constructor
  · intro h
    refine ⟨(Submodule.mem_iInf _).mpr fun i => ?_, fun j hj => ?_⟩
    · have aux (v : N) (hv : v ∈ Submodule.span ℤ (P.coroot '' b.support)) :
          ∃ z : ℤ, (z : ℝ) = P.toLinearMap x v := by
        induction hv using Submodule.span_induction with
        | mem _ hmem =>
          obtain ⟨j,hj,rfl⟩ := hmem
          obtain ⟨n,hn⟩ := h j hj
          exact ⟨n, by rw [Int.cast_natCast]; exact hn.symm⟩
        | zero => exact ⟨0,by simp⟩
        | add a c _ _ ha hc =>
          obtain ⟨u,hu⟩ := ha
          obtain ⟨v,hv⟩ := hc
          exact ⟨u+v,by rw [Int.cast_add, hu, hv, map_add]⟩
        | smul k a _ ha =>
          obtain ⟨u,hu⟩ := ha
          exact ⟨k*u,by rw [Int.cast_mul, hu, map_zsmul, zsmul_eq_mul]⟩
      exact aux _ (b.coroot_mem_span_int i)
    · obtain ⟨n,hn⟩ := h j hj
      rw [hn]; positivity
  · rintro ⟨hx,hh⟩ i hi
    obtain ⟨z,hz⟩ := (Submodule.mem_iInf _).mp hx i
    change (z : ℝ) = P.coroot' i x at hz
    have hn : 0 ≤ z := by exact_mod_cast (hz ▸ hh i hi : (0 : ℝ) ≤ (z : ℝ))
    exact ⟨z.toNat, by rw [← hz]; exact_mod_cast (Int.toNat_of_nonneg hn).symm⟩

/-- Every integral Weyl orbit has a unique dominant weight, even on walls. -/
theorem unique_dominantIntegral [P.IsRootSystem] {x : M} (hx : x ∈ integralWeights P) :
    ∃! y : M, (∃ w : P.weylGroup, w • x = y) ∧ IsDominantIntegralWeight P b y := by
  obtain ⟨y,⟨⟨w,hw⟩,hy⟩,hu⟩ := fundamental_domain b x
  refine ⟨y,⟨⟨w,hw⟩,(dominant_iff_integral_nonneg b y).mpr
    ⟨hw ▸ weyl_mem_integralWeights P w hx,hy⟩⟩,?_⟩
  exact fun z hz => hu z ⟨hz.1,((dominant_iff_integral_nonneg b z).mp hz.2).2⟩

variable [FiniteDimensional ℝ M]

/-- A wall is labeled by the root positive on the chamber. At a point in
its relative interior this is the only positive root vanishing there. -/
def chamberWalls (P : RootPairing ι ℝ M N) (x : M) : Set ι :=
  {i | 0 < P.coroot' i x ∧ ∃ z ∈ closure (weylChamberAt P x),
    ∀ j, 0 < P.coroot' j x → (P.coroot' j z = 0 ↔ j = i)}

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem wall_transport {x : M} (hx : ∀ i, P.coroot' i x ≠ 0) (w : P.weylGroup) :
    chamberWalls P (w • x) = P.weylGroupToPerm w '' chamberWalls P x := by
  have hw := weylGroup_regular P hx w
  have eq (j : ι) (v : M) : P.coroot' (P.weylGroupToPerm w j) (w • v) = P.coroot' j v :=
    w.val.coroot'_weightEquiv j v
  have hcl (v : M) :
      w • v ∈ closure (weylChamberAt P (w • x)) ↔ v ∈ closure (weylChamberAt P x) := by
    rw [closure_weylChamberAt P hw, closure_weylChamberAt P hx]
    exact ⟨fun h j => by simpa only [eq] using h (P.weylGroupToPerm w j),
      fun h i => by obtain ⟨j,rfl⟩ := (P.weylGroupToPerm w).surjective i
                    simpa only [eq] using h j⟩
  ext i
  obtain ⟨j,rfl⟩ := (P.weylGroupToPerm w).surjective i
  have mem : P.weylGroupToPerm w j ∈ P.weylGroupToPerm w '' chamberWalls P x ↔
      j ∈ chamberWalls P x := by
    simp only [Set.mem_image, (P.weylGroupToPerm w).injective.eq_iff, exists_eq_right]
  rw [mem]
  simp only [chamberWalls, Set.mem_ofPred_eq, eq]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨v,hv,hj⟩
    obtain ⟨u,rfl⟩ : ∃ u, w • u = v := ⟨w⁻¹ • v,smul_inv_smul w v⟩
    refine ⟨u,(hcl u).mp hv, fun k hk => ?_⟩
    simpa only [eq, (P.weylGroupToPerm w).injective.eq_iff] using
      hj (P.weylGroupToPerm w k) (by rwa [eq])
  · rintro ⟨u,hu,hj⟩
    refine ⟨w • u,(hcl u).mpr hu, fun k => ?_⟩
    obtain ⟨a,rfl⟩ := (P.weylGroupToPerm w).surjective k
    simpa only [eq, (P.weylGroupToPerm w).injective.eq_iff] using hj a

private theorem rho_closure (z : M) :
    z ∈ closure (weylChamberAt P (weylVector P b)) ↔
      ∀ i, b.IsPos i → 0 ≤ P.coroot' i z := by
  rw [closure_weylChamberAt P (regular_rho b)]
  constructor
  · exact fun h i hi => nonneg_of_mul_nonneg_right (h i) (rho_pos b hi)
  · intro h i
    by_cases hi : b.IsPos i
    · exact mul_nonneg (rho_pos b hi).le (h i hi)
    · have hh : 0 ≤ P.coroot' (P.reflectionPerm i i) z :=
        h _ ((Base.IsPos.neg_iff_not b i).mpr hi)
      rw [neg_coroot, neg_nonneg] at hh
      exact mul_nonneg_of_nonpos_of_nonpos ((rho_sign b i).2.mp hi).le hh

local notation "ρ" => weylVector P b
local notation "s" => weylGroup.ofIdx P

/-- The sum of the Weyl vector and its simple reflection lies in the
relative interior of the corresponding wall. -/
theorem simple_wall_point (i : b.support) :
    ρ + s i • ρ ∈ closure (weylChamberAt P ρ) ∧
    ∀ j, 0 < P.coroot' j ρ → (P.coroot' j (ρ + s i • ρ) = 0 ↔ j = i.val) := by
  have test (j : ι) (hj : b.IsPos j) :
      0 ≤ P.coroot' j (ρ + s i • ρ) ∧ (P.coroot' j (ρ + s i • ρ) = 0 ↔ j = i.val) := by
    rw [map_add, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      P.coroot'_reflection]
    by_cases he : j = i.val
    · subst j
      rw [neg_coroot]
      simp
    · have pos := add_pos (rho_pos b hj) (rho_pos b (hj.reflectionPerm i.property he))
      exact ⟨pos.le,iff_of_false pos.ne' he⟩
  exact ⟨(rho_closure b _).mpr fun j hj => (test j hj).1,
    fun j hj => (test j ((rho_sign b j).1.mpr hj)).2⟩

/-- The positive chamber has precisely the simple-root walls. A nonsimple
positive root splits as a sum, so it cannot vanish in isolation. -/
theorem positive_walls : chamberWalls P ρ = b.support := by
  ext i
  constructor
  · rintro ⟨hi,z,hz,only⟩
    by_contra hn
    obtain ⟨j,k,hj,hk,he⟩ := positiveRoot_eq_positive_add_simple P b
      ((rho_sign b i).1.mpr hi) hn
    have h0 := (only i hi).mpr rfl
    have hzj := (sign_pair (P := P) z j).2.mpr ((rho_closure b z).mp hz j hj)
    have hk' := b.isPos_of_mem_support hk
    have hpos := lt_of_le_of_ne ((rho_closure b z).mp hz k hk')
      (Ne.symm (mt (only k (rho_pos b hk')).mp (fun h => hn (h ▸ hk))))
    have hp : 0 < P.coroot' i z := by
      apply (sign_pair (P := P) z i).1.mp
      rw [he, map_add]
      exact add_pos_of_nonneg_of_pos hzj ((sign_pair (P := P) z k).1.mpr hpos)
    exact hp.ne' h0
  · intro hi
    exact ⟨rho_pos b (b.isPos_of_mem_support hi),_,simple_wall_point b ⟨i,hi⟩⟩

variable [P.IsRootSystem]

include b in
/-- Every chamber has as many walls as the rank of the root system. -/
theorem chamber_wall_count (x : M) (hx : ∀ i, P.coroot' i x ≠ 0) :
    (chamberWalls P x).ncard = Module.finrank ℝ M := by
  obtain ⟨w,hw⟩ := weylGroup_transitive_chambers P (regular_rho b) hx
  rw [weylGroup_chamber_image P (regular_rho b)] at hw
  have same := (weylChamberAt_eq_iff_positiveRoots_eq P
    (weylGroup_regular P (regular_rho b) w) hx).mp hw
  have heq : chamberWalls P x = chamberWalls P (w • ρ) := by
    ext i
    have sign (j) : 0 < P.coroot' j (w • ρ) ↔ 0 < P.coroot' j x := Set.ext_iff.mp same j
    simp only [chamberWalls, mem_ofPred_eq, hw, sign]
  rw [heq, wall_transport (regular_rho b), positive_walls, Set.ncard_image_of_injective _
      (P.weylGroupToPerm w).injective, Set.ncard_coe_finset]
  simpa using (Module.finrank_eq_card_basis b.toWeightBasis).symm

/-- A common facet witnessed by a point of both closures at which only
one positive root of the first chamber vanishes, with opposite sides. -/
def adjacentChambers (P : RootPairing ι ℝ M N) (A B : Set M) : Prop :=
  ∃ x y : M, (∀ i, P.coroot' i x ≠ 0) ∧ (∀ i, P.coroot' i y ≠ 0) ∧
    A = weylChamberAt P x ∧ B = weylChamberAt P y ∧
    ∃ i, 0 < P.coroot' i x ∧ P.coroot' i y < 0 ∧
      ∃ z ∈ closure A ∩ closure B, ∀ j, 0 < P.coroot' j x → (P.coroot' j z = 0 ↔ j = i)

omit [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private theorem move_point {x z : M} (hx : ∀ i, P.coroot' i x ≠ 0)
    (hz : z ∈ closure (weylChamberAt P x)) (w : P.weylGroup) :
    w • z ∈ closure (weylChamberAt P (w • x)) := by
  rw [closure_weylChamberAt P (weylGroup_regular P hx w)]
  rw [closure_weylChamberAt P hx] at hz
  intro i
  obtain ⟨j,rfl⟩ := w.val.indexEquiv.surjective i
  change 0 ≤ P.coroot' _ (w.val.weightEquiv x) * P.coroot' _ (w.val.weightEquiv z)
  simpa only [w.val.coroot'_weightEquiv] using hz j

omit [P.IsRootSystem] in
/-- Following a simple reflection after any word crosses a single facet. -/
theorem simple_step (w : P.weylGroup) (i : b.support) :
    adjacentChambers P (weylChamberAt P (w • ρ)) (weylChamberAt P ((w * s i) • ρ)) := by
  let z := ρ + s i • ρ
  have hr := regular_rho b
  obtain ⟨hz,only⟩ := simple_wall_point b i
  have fixed : s i • z = z := by
    have h0 := (only i (rho_pos b (b.isPos_of_mem_support i.property))).mpr rfl
    rw [weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul, P.reflection_apply,
      show P.coroot' i z = 0 from h0, zero_smul, sub_zero]
  have eq (j : ι) (v : M) : P.coroot' (P.weylGroupToPerm w j) (w • v) = P.coroot' j v :=
    w.val.coroot'_weightEquiv j v
  have pos := rho_pos b (b.isPos_of_mem_support i.property)
  refine ⟨_,_,weylGroup_regular P hr w,weylGroup_regular P hr (w * s i),rfl,rfl,
    P.weylGroupToPerm w i,by rwa [eq],?_,w • z,⟨move_point hr hz w,?_⟩,?_⟩
  · rw [mul_smul, eq, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      P.coroot'_reflection, neg_coroot]
    exact neg_neg_of_pos pos
  · have h := move_point hr hz (w * s i)
    rw [mul_smul w (s i) (ρ + s i • ρ), show s i • (ρ + s i • ρ) = z from fixed] at h
    exact h
  · intro j
    obtain ⟨k,rfl⟩ := (P.weylGroupToPerm w).surjective j
    rw [eq, eq, (P.weylGroupToPerm w).injective.eq_iff]
    exact only k

include b in
/-- Any two chambers are connected by a finite gallery across common facets.
The letters of a word for the relative Weyl group element give its steps. -/
theorem chamber_gallery {x y : M} (hx : ∀ i, P.coroot' i x ≠ 0) (hy : ∀ i, P.coroot' i y ≠ 0) :
    Relation.ReflTransGen (adjacentChambers P) (weylChamberAt P x) (weylChamberAt P y) := by
  have hr := regular_rho b
  obtain ⟨u,hu⟩ := weylGroup_transitive_chambers P hr hx
  obtain ⟨v,hv⟩ := weylGroup_transitive_chambers P hr hy
  rw [weylGroup_chamber_image P hr] at hu hv
  have path (l : List b.support) (w : P.weylGroup) :
      Relation.ReflTransGen (adjacentChambers P) (weylChamberAt P (w • ρ))
        (weylChamberAt P ((w * eval b l) • ρ)) := by
    induction l generalizing w with
    | nil => rw [eval_nil,mul_one]
    | cons i l ih =>
      rw [eval_cons, ← mul_assoc]
      exact .head (simple_step b w i) (ih _)
  obtain ⟨l,hl⟩ := exists_word b (u⁻¹ * v)
  simpa only [hl, mul_inv_cancel_left, hu, hv] using path l u

end CatLib.LieTheory
