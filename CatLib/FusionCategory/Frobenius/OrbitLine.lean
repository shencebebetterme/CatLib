/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:29:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitPivots
public import CatLib.FusionCategory.Frobenius.RelativeUnitStage

/-! # Detecting the contribution of a single suborbit to a relation -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}

local notation "k" => orbitIndex (B)

theorem Vanishes.quotient (pr : P.IsPrime) {w u : ℂ} (hw : Vanishes P w)
    (iu : IsIntegral ℤ u) (hu : ¬ Vanishes P u) : Vanishes P (w/u) := by
  obtain ⟨a,ha,c,hc,e⟩ := hw
  let t : Zbar := ⟨u,iu⟩
  have ht : t ∉ P := fun h => hu ⟨1,fun m => pr.ne_top (P.eq_top_of_isUnit_mem m isUnit_one),
    t,h,by simp [t]⟩
  have ne : u ≠ 0 := fun h => hu (h.symm ▸ Vanishes.zero pr)
  refine ⟨a*t,fun m => (pr.mem_or_mem m).elim ha ht,c,hc,?_⟩
  rw [Subalgebra.coe_mul,← e]
  change (a : ℂ) * u * (w/u) = _
  field_simp

/-- If the relation has a locally invertible coefficient on a line
over H modulo L, all survivors on that line may be removed together. -/
theorem line_elimination (test : ScalarTest s V l b) (place : AtPlace s b l P)
    (le : H ≤ K n) (stay : ¬ MovesOver (K n) H P)
    (L : Submodule ℚ ℂ) (stable : ∀ t ∈ H, ∀ w ∈ L, t*w ∈ L)
    (y : I) (cover : ∀ i ∈ piece C n x, i ∈ V → d i ∈ L ∨
      (d i / d y ∈ H ∧ IsIntegral ℤ (d i / d y)))
    {z u : ℂ} (iz : IsIntegral ℤ z) (kill : IsIntegral ℤ (z/b))
    (mem : ∀ j ∈ piece C n x, z*d j ∈ K n)
    (mu : u ∈ H) (iu : IsIntegral ℤ u) (nz : ¬ Vanishes P u)
    (rem : z/(k x n : ℂ) - u*d y ∈ L) :
    orbitSpan n x ≤ L := by
  have pr := place.1.isPrime
  obtain ⟨r,hr,eq⟩ := relation_trace place le stay iz kill mem
  have un : u ≠ 0 := fun h => nz (h.symm ▸ Vanishes.zero pr)
  have all : ∀ i ∈ O n x, d i ∈ L := by
    apply local_elimination pr L stable
    intro i hi
    have hi' := (mem_filter.mp hi).2
    by_cases hit : i ∈ V
    · rcases cover i hi' hit with kept | ⟨m,it⟩
      · refine ⟨fun _ => 0,fun _ _ => ⟨H.zero_mem,Vanishes.zero pr⟩,?_⟩
        simpa using kept
      let t := d i / d y / u
      refine ⟨fun j => t*r j,fun j hj => ?_,?_⟩
      · obtain ⟨mj,vj⟩ := hr j (mem_filter.mp hj).2
        refine ⟨H.mul_mem (H.div_mem m mu) mj,?_⟩
        dsimp only [t]
        rw [div_mul_eq_mul_div]
        exact (vj.mul it).quotient pr iu nz
      simp only [mul_assoc,← mul_sum,eq]
      have h := L.neg_mem (stable _ (H.div_mem m mu) _ rem)
      convert h using 1
      rw [mul_sub,neg_sub]
      congr 1
      have dy := (signed_weights C).nonzero y
      field_simp
    obtain ⟨c,hc,e⟩ := missing_row test place le stay hit
    rw [(piece_eq_iff ..).mpr hi'] at hc e
    refine ⟨c,fun j hj => hc j (mem_filter.mp hj).2,?_⟩
    rw [e,sub_self]
    exact L.zero_mem
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact all _ i.property


def unitBlock (n : ℕ) (x y : I) := orbit (B) (unitStage n x).mem y

/-- Relative coefficient of the unit-actor suborbit of y. -/
def unitPart (n : ℕ) (x y : I) (c : I → ℤ) : ℂ :=
  ∑ j ∈ O n x, if j ∈ unitBlock n x y then
    (c j : ℂ) * (d j / d y) else 0

theorem unit_ratio (p : PivotalStructure C) (hs : p.IsSpherical)
    {i : I} (hi : i ∈ unitBlock n x y) : d i / d y ∈ dimField (unitActors n x) := by
  rw [show unitActors n x = {a | (unitStage n x).mem a} from Set.ext fun _ => unitStage_iff.symm,
    field_mem (closed_labels _),← translate_iff p hs _ y,div_mul_cancel₀ _ ((signed_weights C).nonzero y)]
  exact member hi

theorem outside_stable (test : ScalarTest s V l b) (n : ℕ) (x y : I) :
    StableOn n x (V \ unitBlock n x y) (dimField (unitActors n x)) := by
  rw [show unitActors n x = {a | (unitStage n x).mem a} from Set.ext fun _ => unitStage_iff.symm]
  apply stable_of_action (S := unitStage n x)
  rintro i ⟨hi,hit,out⟩ j hj
  refine ⟨(inside hi hj).1,(scalar_support test hi hj).mpr hit,fun h => out ?_⟩
  obtain ⟨a,ha,occ⟩ := hj
  exact trans (B) (closed_labels (unitStage n x)) h
    ⟨_,(closed_labels (unitStage n x)).dual ha,((B).occurs_left_dual a i j).mp occ⟩

/-- A nonvanishing suborbit coefficient makes the entire suborbit
redundant in the rational span of the survivors. -/
theorem remove_unit_orbit (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (place : AtPlace s b l P)
    (stay : ¬ MovesOver (K n) (dimField (unitActors n x)) P)
    (hy : y ∈ piece C n x) (hit : y ∈ V) {c : I → ℤ}
    (kill : KilledRow n x b c) (nz : ¬ Vanishes P (unitPart n x y c)) :
    space (piece C n x ∩ (V \ unitBlock n x y)) = orbitSpan n x := by
  refine le_antisymm (space_subset Set.inter_subset_left) ?_
  let r := fun j => if j ∈ V then (1:ℤ)*c j else 0
  let z := ∑ j ∈ O n x, (r j : ℂ) * d j
  refine line_elimination test place (units_le n x) stay _
    (outside_stable test n x y) y ?_
    (z := (k x n : ℂ)*z) ((isIntegral_natCast _).mul (IsIntegral.sum _ fun j _ =>
      (isIntegral_intCast _).mul (dim_integral C j))) (kill.restrict test 1) ?_ ?_ ?_ nz ?_
  · intro i hi vi
    by_cases h : i ∈ unitBlock n x y
    · exact Or.inr ⟨unit_ratio p hs h,(inside hy h).2.1⟩
    exact Or.inl (member (U := piece C n x ∩ (V \ unitBlock n x y)) ⟨hi,vi,h⟩)
  · intro j hj
    rw [mul_assoc]
    refine (K n).mul_mem ((K n).natCast_mem _) ?_
    unfold z
    rw [sum_mul]
    refine (K n).sum_mem fun i hi => ?_
    rw [mul_assoc]
    refine (K n).mul_mem ((K n).intCast_mem _) (product_mem ?_)
    rwa [(piece_eq_iff ..).mpr (mem_filter.mp hi).2]
  · apply IntermediateField.sum_mem
    intro j _
    split
    next h => exact IntermediateField.mul_mem _ (IntermediateField.intCast_mem _ _) (unit_ratio p hs h)
    exact IntermediateField.zero_mem _
  · apply IsIntegral.sum
    intro j _
    split
    next h => exact (isIntegral_intCast _).mul (inside hy h).2.1
    exact isIntegral_zero
  have kn : (k x n : ℂ) ≠ 0 := left_ne_zero_of_mul
    ((index_weight s x n) ▸ categoricalDimOfIso_ne_zero ℂ s)
  unfold z unitPart
  rw [mul_div_cancel_left₀ _ kn,sum_mul,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro j hj
  by_cases h : j ∈ unitBlock n x y
  · have v := (scalar_support test hy h).mpr hit
    simp only [r,v,h,ite_true,one_mul,mul_assoc,div_mul_cancel₀ _ ((signed_weights C).nonzero y),sub_self]
    exact Submodule.zero_mem _
  by_cases v : j ∈ V
  · simp only [r,v,h,ite_true,ite_false,one_mul,zero_mul,sub_zero]
    simpa only [Rat.smul_def,Rat.cast_intCast] using
      (space (piece C n x ∩ (V \ unitBlock n x y))).smul_mem (c j : ℚ)
        (member (U := piece C n x ∩ (V \ unitBlock n x y)) ⟨(mem_filter.mp hj).2,v,h⟩)
  simp [r,v,h]


theorem many_survivors (test : ScalarTest s V l b)
    (hy : y ∈ piece C n x) (hit : y ∈ V)
    (span : space (piece C n x ∩ (V \ unitBlock n x y)) = orbitSpan n x) :
    finrank ℚ (orbitSpan n x) + (univ.filter (· ∈ unitBlock n x y)).card ≤
      (univ.filter (· ∈ piece C n x ∩ V)).card := by
  let R := piece C n x ∩ (V \ unitBlock n x y)
  let S := univ.filter (· ∈ R)
  let W := univ.filter (· ∈ unitBlock n x y)
  have h : finrank ℚ (orbitSpan n x) ≤ S.card := by
    rw [← span]
    unfold S
    convert degree_le R using 2
    congr 1
    ext
    simp
  have dis : Disjoint S W := disjoint_left.mpr fun _ hi hj =>
    (mem_filter.mp hi).2.2.2 (mem_filter.mp hj).2
  refine (Nat.add_le_add h (le_refl W.card)).trans ?_
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases mem_union.mp hj with a | a
  · exact ⟨(mem_filter.mp a).2.1,(mem_filter.mp a).2.2.1⟩
  have m := (mem_filter.mp a).2
  exact ⟨(inside hy m).1,(scalar_support test hy m).mpr hit⟩

theorem part_vanishes (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (place : AtPlace s b l P)
    (stay : ¬ MovesOver (K n) (dimField (unitActors n x)) P)
    (hy : y ∈ piece C n x) (hit : y ∈ V) {c : I → ℤ}
    (kill : KilledRow n x b c)
    (small : (univ.filter (· ∈ piece C n x ∩ V)).card <
      finrank ℚ (orbitSpan n x) + (univ.filter (· ∈ unitBlock n x y)).card) :
    Vanishes P (unitPart n x y c) := by
  by_contra nz
  exact small.not_ge (many_survivors test hy hit
    (remove_unit_orbit p hs test place stay hy hit kill nz))

end CatLib.Frobenius.Tower.OrbitDegree
