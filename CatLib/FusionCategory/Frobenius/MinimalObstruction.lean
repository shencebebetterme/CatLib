/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:30:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SurvivingEdges
public import CatLib.FusionCategory.Frobenius.DegreeTwoGenerator

/-! # Minimal spherical obstructions

Induct on the number of simple classes before imposing any symmetry
on the generator. The pivot restricts to each proper fusion subcategory.
Thus every label outside the common support must generate the entire
category. In nontrivial grading this preserves the whole adjoint stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Tower LocalChain Finset
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "γ" => fusionUniversalGrading ℂ C

/-- Only smaller spherical categories in the standard universes enter
the induction. -/
def Smaller (r : ℕ) : Prop :=
  ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
    (q : PivotalStructure E), q.IsSpherical → Fintype.card (SimpleClass E) < r → Divisibility E

theorem generated_rank_lt (x : I) (ng : ¬ IsTensorGenerator x.rep)
    [Fintype (SimpleClass (Local.generated x.rep).Category)] :
    Fintype.card (SimpleClass (Local.generated x.rep).Category) < Fintype.card I := by
  let S := Local.generated x.rep
  have miss : ∃ i, ¬ S.mem i := by
    by_contra! all
    apply ng
    change LocalChain.generated x.rep = ⊤
    rw [← Local.generated_property]
    apply top_unique
    exact fun _ _ i _ => all i
  obtain ⟨y,hy⟩ := miss
  rw [Fintype.card_congr S.simpleEquiv]
  exact Fintype.card_subtype_lt hy

theorem of_smaller (p : PivotalStructure C) (hs : p.IsSpherical)
    (ih : Smaller (Fintype.card I)) (x : I) (ng : ¬ IsTensorGenerator x.rep)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_generated_simple s x.rep
  intro _ i _
  let S := Local.generated x.rep
  exact ih S.Category _ (hs.restrict S.property.ι) (generated_rank_lt x ng)
    (simpleDoubleDualIso ℂ) i.rep (simpleDoubleDualIso ℂ i)

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

structure MinimalObstruction (p : PivotalStructure C) (hs : p.IsSpherical)
    (V : Set I) (l : ℕ) : Prop extends JointObstruction p hs V l where
  generators : ∀ i ∉ V, IsTensorGenerator i.rep
  nonnilpotent : ∀ i ∉ V, ¬ NilpotentSide i.rep
  nonbraided : ¬ Nonempty (BraidedCategory C)
  stageRank : ∀ n, 4 ≤ (univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card

theorem minimal_of_failure (p : PivotalStructure C) (hs : p.IsSpherical)
    (ih : Smaller (Fintype.card I)) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ MinimalObstruction p hs V l := by
  obtain ⟨V,l,out,joint,miss⟩ := joint_failures p hs s x fail
  refine ⟨V,l,out,joint,fun i hi => ?_,fun i hi nil => ?_,fun br => ?_,fun n => ?_⟩
  · exact Classical.byContradiction fun ng => miss i hi (of_smaller p hs ih i ng s)
  · apply miss i hi
    rw [sq,mul_div_assoc]
    exact (IntrinsicSphericalization.intrinsicDimension_isIntegral s).mul
      (global_div_norm_of_nilpotent_side i.rep nil s (s i))
  · let := br.some
    exact fail (divisibility_of_braided C s x.rep (s x))
  by_contra! small
  exact fail (divisibility_of_stage_le_three (C := C) (n := n) (by omega) s x.rep (s x))


namespace MinimalObstruction
variable {p : PivotalStructure C} {hs : p.IsSpherical} {V : Set (SimpleClass C)} {l : ℕ}
  (h : MinimalObstruction p hs V l)
include h

theorem degree {i : I} (hi : i ∉ V) :
    orderOf ((γ).degree i) = Nat.card (fusionUniversalGradingGroup ℂ C) := by
  simpa only [SimpleClass.of_rep] using orderOf_eq_card_of_zpowers_eq_top
    ((h.generators i hi).zpowers_degree ℂ)

theorem neutral (nt : Nat.card (fusionUniversalGradingGroup ℂ C) ≠ 1)
    {n : ℕ} {a : I} (ha : a ∈ (B).upperCentralSeries (n+1)) : a ∈ V := by
  have e : (γ).degree a = 1 := by
    apply ((B).universalDegree_eq_one_iff (fusionBasedRingData_isFusion ℂ).2 a).mpr
    refine (B).generated_subset (closed_ad (B) Set.univ) ?_ ha
    rintro k ⟨i,_,occ⟩
    exact .of_mem ⟨i,Set.mem_univ _,occ⟩
  by_contra no
  exact nt ((h.degree no).symm.trans (by rw [e,orderOf_one]))

theorem covers (nt : Nat.card (fusionUniversalGradingGroup ℂ C) ≠ 1)
    {n : ℕ} {a : I} (ha : a ∈ (B).upperCentralSeries (n+1)) (x : I) :
    ∃ i ∈ piece C (n+1) x, i ∈ V ∧ ∃ j ∈ piece C (n+1) x, j ∈ V ∧ (B).Occurs a i j :=
  h.toJointObstruction.edge ha (h.neutral nt ha) x

theorem pair_positive (nt : Nat.card (fusionUniversalGradingGroup ℂ C) ≠ 1)
    {n : ℕ} {x y a : I} (out : x ∉ V) (pair : piece C (n+1) x = {x,y})
    (ha : a ∈ (B).upperCentralSeries (n+1)) :
    0 < fusionMultiplicity ℂ a.rep y.rep y.rep := by
  have one : ∀ i ∈ piece C (n+1) x, i ∈ V → i = y := by
    rw [pair]
    intro i hi vi
    exact (show i = x ∨ i = y from hi).resolve_left (fun e => out (e ▸ vi))
  obtain ⟨i,hi,vi,j,hj,vj,occ⟩ := h.covers nt ha x
  rw [one i hi vi,one j hj vj] at occ
  exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ((Perron.occurs ..).mp occ :
    Perron.N a y y ≠ 0))

end MinimalObstruction

/-- The rank induction test does not require a self-dual generator. -/
def MinimalTest : Prop :=
  ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
    [IsFusionCategory ℂ (Center E)] [Fintype (SimpleClass (Center E))]
    (q : PivotalStructure E) (sphere : q.IsSpherical),
    Smaller (Fintype.card (SimpleClass E)) → ∀ V l, MinimalObstruction q sphere V l →
    ∀ x ∉ V, IsIntegral ℤ
      (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := E) ℂ) ^ 2 /
        squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x))

theorem minimal_step (test : MinimalTest) (r : ℕ) (ih : Smaller r) : Smaller (r+1) := by
  intro E _ _ _ q sphere rank
  by_cases lt : Fintype.card (SimpleClass E) < r
  · exact ih E q sphere lt
  have eq : Fintype.card (SimpleClass E) = r := by omega
  subst r
  let := fusionCategory_center ℂ E
  let := SimpleClass.fintype ℂ (Center E)
  intro s X _ u
  let x := SimpleClass.of X
  let t := simpleDoubleDualIso (C := E) ℂ
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (t x) u,
    intrinsic_eq_spherical s q sphere,← intrinsic_eq_spherical t q sphere]
  by_contra fail
  obtain ⟨V,l,out,h⟩ := minimal_of_failure q sphere ih t x fail
  exact fail (test E q sphere ih V l h x out)

theorem divisibility_of_minimal_test (test : MinimalTest)
    (D : Type*) [Category* D] [FusionCategory ℂ D] : Divisibility D := by
  have all (r : ℕ) : Smaller r := by
    induction r with
    | zero => exact fun _ _ _ _ _ _ lt => (Nat.not_lt_zero _ lt).elim
    | succ r ih => exact minimal_step test r ih
  apply divisibility_of_spherical _ D
  intro E _ _ _ q sphere
  exact (divisibility_iff_spherical q sphere).mp
    (all _ E q sphere (Nat.lt_succ_self _))

theorem minimal_test_iff : MinimalTest ↔
    ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E := by
  refine ⟨fun test E _ _ => divisibility_of_minimal_test test E,?_⟩
  intro all E _ _ _ _ _ _ _ _ _ _ _ x _
  exact all E (simpleDoubleDualIso ℂ) x.rep (simpleDoubleDualIso ℂ x)

end CatLib.Frobenius
