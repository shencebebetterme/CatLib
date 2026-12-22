/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:57:16 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionGraph
public import CatLib.Modular.WZW.ProbeRotation

/-! # Rotation from a level-one coweight

Subtract the dual Coxeter number times the coweight from ρ. Every
root evaluation stays nonzero and strictly within the level-zero
bounds. Its dominant translate must therefore be ρ.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Corner
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {t : DynkinType} {k : ℕ}
local notation "O" => Weight.vacuum t k
local notation "P" => t.rootPairing ℝ
local notation "H" => t.dualCoxeter
local notation "I" => Fin t.rank
variable (a : Weight t 1)

def along (k : ℕ) : Weight t k :=
  ⟨fun i => k * a.val i,by
    have e : t.level (fun i => k * a.val i) = k * t.level a.val := by
      simp only [level,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [e]
    simpa using Nat.mul_le_mul_left k a.property⟩

theorem shifted (k : ℕ) :
    (along a k).shifted = t.weylVector + k • a.vector := by
  apply t.dynkinCoordinates.injective
  ext j
  rw [Weight.coordinates_shifted,coordinates_add,Pi.add_apply,
    show t.dynkinCoordinates t.weylVector = fun _ => 1 from t.dynkinCoordinates.apply_symm_apply _]
  have e : t.dynkinCoordinates (k • a.vector) j = (k:ℤ) * (a.val j : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    rw [dynkinCoordinates_apply,Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℝ,
      LinearMap.map_smul₂, smul_eq_mul, ← dynkinCoordinates_apply,
      Weight.vector,Equiv.apply_symm_apply,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  rw [e]
  simp [along,add_comm]

def Integral : Prop := ∀ i,
  (P).root' (t.simpleIndex ℝ i) a.vector ∈ Set.range (Int.cast : ℤ → ℝ)

theorem integral_of_scale (h : ∀ i, a.val i ≠ 0 → t.corootScale i = 1) :
    Integral a := by
  intro i
  have u := t.dynkinCoordinates_apply a.vector i
  rw [Weight.vector,Equiv.apply_symm_apply,t.levelForm.symmetric.eq,t.levelForm_simple] at u
  change ((a.val i : ℤ) : ℝ) = (t.corootScale i : ℝ) * _ at u
  by_cases p : a.val i = 0
  · rw [p,Nat.cast_zero,Int.cast_zero] at u
    have ne : (t.corootScale i : ℝ) ≠ 0 := by exact_mod_cast (t.corootScale_pos i).ne'
    exact ⟨0,(Int.cast_zero (R := ℝ)).trans ((mul_eq_zero.mp u.symm).resolve_left ne).symm⟩
  rw [h i p,Nat.cast_one,one_mul] at u
  exact ⟨_,u⟩

variable {a} (h : Integral a)
include h

theorem root_integral (i : (t.realisation ℝ).idx) :
    (P).root' i a.vector ∈ Set.range (Int.cast : ℤ → ℝ) := by
  choose f hf using h
  obtain ⟨g,_,_,e⟩ := (t.base ℝ).exists_root_eq_sum_int i
  rw [Finset.sum_subtype (p := (· ∈ (t.base ℝ).support)) _ (by simp) (F := inferInstance),
    ← (t.simpleIndex ℝ).sum_comp] at e
  refine ⟨∑ j, g (t.simpleIndex ℝ j) * f j,?_⟩
  unfold RootPairing.root'
  rw [e,map_sum,LinearMap.sum_apply,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul,LinearMap.smul_apply,zsmul_eq_mul,Int.cast_mul,hf]

theorem regular (i : (t.realisation ℝ).idx) :
    let x := t.weylVector - (H) • a.vector
    (P).root' i x ≠ 0 ∧ |(P).root' i x| < (H : ℝ) := by
  have pos (j : t.PositiveRoot) : (P).root' j (t.weylVector - (H) • a.vector :
      t.levelForm.lattice) ≠ 0 ∧ |(P).root' j (t.weylVector - (H) • a.vector :
      t.levelForm.lattice)| < (H : ℝ) := by
    have hp := (Weight.vacuum t 0).rootValue_mem j
    have hq := (along a (H)).rootValue_mem j
    rw [Weight.rootValue,Weight.shifted_vacuum,shiftedLevel,zero_add] at hp
    rw [Weight.rootValue,shifted,Submodule.coe_add,Submodule.coe_smul_of_tower,
      ← Nat.cast_smul_eq_nsmul ℝ,map_add,map_smul,smul_eq_mul,shiftedLevel,Nat.cast_add] at hq
    obtain ⟨m,r⟩ := root_integral h j
    rw [← r] at hq
    obtain ⟨l,u⟩ := hp
    obtain ⟨g,b⟩ := hq
    have hm : m = 0 ∨ m = 1 := by
      have v : 0 < (H : ℝ) := by exact_mod_cast t.dualCoxeter_pos
      have r : (-1:ℝ) < m := (mul_lt_mul_iff_right₀ v).mp (by linarith)
      have q : (m:ℝ) < 2 := (mul_lt_mul_iff_right₀ v).mp (by linarith)
      norm_cast at r q
      omega
    rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,← Nat.cast_smul_eq_nsmul ℝ,
      map_sub,map_smul,smul_eq_mul,← r,abs_lt]
    rcases hm with rfl|rfl <;> push_cast <;> constructor <;> first | constructor <;> linarith | intro e; linarith
  let := (P).indexNeg
  by_cases hi : (t.base ℝ).IsPos i
  · exact pos ⟨i,hi⟩
  have p := pos ⟨-i,(RootPairing.Base.IsPos.neg_iff_not _ _).mpr hi⟩
  simpa only [RootPairing.root',RootPairing.root_neg_index,map_neg,LinearMap.neg_apply,
    neg_ne_zero,abs_neg] using p

theorem rotation (k : ℕ) : ∃ w : t.WeylGroup, (along a k).shifted.val =
    w.val t.weylVector + (t.shiftedLevel k : ℝ) • a.vector.val := by
  let x := t.weylVector - (H) • a.vector
  obtain ⟨w,p,_⟩ := t.dominant_representative x
  have b (i : (t.realisation ℝ).idx) :
      (P).root' i (t.onLattice w x) ≠ 0 ∧ |(P).root' i (t.onLattice w x)| < (H : ℝ) := by
    obtain ⟨j,hj⟩ := (P).exists_root'_apply_eq_of_mem_closure_range_coreflection w.property i
    change (P).root' i (w.val x) ≠ 0 ∧ |(P).root' i (w.val x)| < (H : ℝ)
    rw [hj]
    exact regular h j
  have inside := (t.interior_iff 0 (t.onLattice w x)).mpr (by
    constructor
    · intro i
      have u := (b (t.simpleIndex ℝ i)).1
      apply lt_of_le_of_ne (p i)
      intro e
      have g := t.dynkinCoordinates_apply (t.onLattice w x) i
      rw [← e,Int.cast_zero,t.levelForm.symmetric.eq,t.levelForm_simple] at g
      have ne : (↑(t.lacing / t.d i) : ℝ) ≠ 0 := by exact_mod_cast (t.corootScale_pos i).ne'
      exact mul_ne_zero ne u g.symm
    · rw [shiftedLevel,zero_add]
      exact (le_abs_self _).trans_lt (b _).2)
  obtain ⟨c,eq⟩ := (t.shiftedEquiv 0).surjective ⟨_,inside⟩
  have ce : c = Weight.vacuum t 0 :=
    Subtype.ext (funext fun i => Nat.eq_zero_of_le_zero ((t.coord_le_level c.val i).trans c.property))
  have y : t.onLattice w x = t.weylVector := by
    have r : c.shifted = t.onLattice w x := congrArg Subtype.val eq
    rw [← r,ce,Weight.shifted_vacuum]
  have z : t.onLattice w⁻¹ t.weylVector = x := by
    rw [← y,← onLattice_mul,inv_mul_cancel,onLattice_one]
  refine ⟨w⁻¹,?_⟩
  rw [show (w⁻¹).val t.weylVector.val = x.val from congrArg Subtype.val z,shifted]
  simp only [x,Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul_of_tower,
    shiftedLevel,Nat.cast_add,add_smul,Nat.cast_smul_eq_nsmul]
  abel

theorem character (b : Weight t k) : t.character k b.val (along a k) =
    t.centralPhase a.vector b.degree * (b.qdim : ℂ) := by
  obtain ⟨w,p⟩ := rotation h k
  have e : t.probeValue k b.integrableModule (along a k).val =
      t.centralPhase a.vector b.degree * t.probeValue k b.integrableModule (O).val :=
    t.probeValue_rotation k b.integrableModule b.val _ b.alcoveVector_highest w _ h p
  rwa [probeValue_integrable,probeValue_integrable,b.actualCharacter_eq _ (t.characters b),
    b.actualCharacter_eq _ (t.characters b),character_qdim] at e

theorem qdim : (along a k).qdim = 1 := by
  let x := along a k
  let S := t.normalizedS k
  have unit (b : Weight t k) : ∑ c, S b c * star (S b c) = 1 := by
    change (S * star S) b b = 1
    rw [Matrix.mem_unitaryGroup_iff.mp (t.normalizedS_unitary k), Matrix.one_apply_eq]
  have eq (b : Weight t k) : S x b =
      t.centralPhase a.vector b.degree * (x.qdim : ℂ) * S (O) b := by
    have e := character h b
    rw [character_alcove,div_eq_iff (t.normalizedS_vacuum_ne_zero k _)] at e
    unfold S x
    rw [normalizedS_symmetric _ _ (along _ _) b,e,t.normalizedS_vacuum_qdim k (along _ _),
      t.normalizedS_vacuum_qdim k b]
    ring
  have g : (x.qdim : ℂ)^2 = 1 := by
    calc
      _ = (x.qdim : ℂ)^2 * ∑ b, S (O) b * star (S (O) b) := by rw [unit,mul_one]
      _ = ∑ b, S x b * star (S x b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have p : t.centralPhase a.vector b.degree * star (t.centralPhase a.vector b.degree) = 1 := by
          rw [centralPhase,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
          simp [map_mul,map_ofNat]
        rw [eq,star_mul,star_mul,show star (x.qdim : ℂ) = (x.qdim : ℂ) by simp]
        linear_combination - (x.qdim : ℂ)^2 * S (O) b * star (S (O) b) * p
      _ = 1 := unit x
  have e : x.qdim ^ 2 = 1 := by exact_mod_cast g
  change x.qdim = 1
  nlinarith [x.qdim_pos]

end CatLib.WZW.Corner
