/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 10:56:18 +08:00
-/
module

public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Center.RelativeInductionWeight
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Finiteness.ModularBound
public import CatLib.FusionCategory.Sphericalization.WeakIntegrality

/-! # Rank finiteness of weakly integral fusion categories

The class equation for the induced unit has length at most the rank,
counting each constituent with its multiplicity. Every term divides
the global Frobenius–Perron dimension by modularity of the center.

See Etingof–Nikshych–Ostrik, *On fusion categories*, Proposition 8.38.
The route through the class equation follows quantum-topology, R221
(`RankFiniteness.IntegerFPdim.Proofs`, revision 4934c65).
Here we use the restriction matrix and the integral-constituent theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical
universe u v w
set_option backward.isDefEq.respectTransparency false

/-- A common Landau bound for all lengths at most `r`. -/
def weaklyIntegralDimensionBound (r : ℕ) : ℕ :=
  (Finset.range (r + 1)).sup modularDimensionBound

/-- A weighted class equation. Zero weights impose no divisibility condition.
The squared norm of the multiplicity vector controls the number of terms. -/
theorem exists_of_weighted_class_equation {J : Type*} [Fintype J] {r D : ℕ}
    (w m : J → ℕ) (hr : ∑ j, w j * w j ≤ r) (hD : D = ∑ j, w j * m j)
    (hu : ∃ j, w j ≠ 0 ∧ m j = 1)
    (hd : ∀ j, w j ≠ 0 → 0 < m j ∧ m j ∣ D) :
    ∃ (n : ℕ) (f : Fin n → ℕ), n ≤ r ∧ D = ∑ i, f i ∧
      (∃ i, f i = 1) ∧ ∀ i, 0 < f i ∧ f i ∣ D := by
  let I := Σ j, Fin (w j)
  let e := (Fintype.equivFin I).symm
  have hI : Fintype.card I ≤ r := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    exact (Finset.sum_le_sum fun j _ => Nat.le_mul_self (w j)).trans hr
  let f (i) := m (e i).1
  have hsum : D = ∑ i, f i := by
    rw [hD, Equiv.sum_comp e (fun a : I => m a.1), Fintype.sum_sigma]
    simp
  have hf (i) := hd (e i).1 (Nat.ne_of_gt (Fin.pos (e i).2))
  obtain ⟨j,hj,mj⟩ := hu
  have h1 : ∃ i, f i = 1 := by
    obtain ⟨i,hi⟩ := e.surjective ⟨j,⟨0,Nat.pos_of_ne_zero hj⟩⟩
    exact ⟨i, by simpa only [f,hi] using mj⟩
  exact ⟨_,f,hI,hsum,h1,hf⟩

/-- A class equation of bounded length has bounded total. -/
theorem le_of_class_equation {n r D : ℕ} (f : Fin n → ℕ)
    (hI : n ≤ r) (hsum : D = ∑ i, f i) (h1 : ∃ i, f i = 1)
    (hf : ∀ i, 0 < f i ∧ f i ∣ D) : D ≤ weaklyIntegralDimensionBound r := by
  refine le_trans (b := modularDimensionBound n) ?_
    (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hI)))
  rw [hsum]
  exact (exists_bound_of_dvd_sum _).choose_spec f (fun i => (hf i).1) h1
    (fun i => hsum ▸ (hf i).2)

/-- A weighted class equation of bounded length has bounded total. -/
theorem le_of_weighted_class_equation {J : Type*} [Fintype J] {r D : ℕ}
    (w m : J → ℕ) (hr : ∑ j, w j * w j ≤ r) (hD : D = ∑ j, w j * m j)
    (hu : ∃ j, w j ≠ 0 ∧ m j = 1)
    (hd : ∀ j, w j ≠ 0 → 0 < m j ∧ m j ∣ D) :
    D ≤ weaklyIntegralDimensionBound r := by
  obtain ⟨n,f,hI,hsum,h1,hf⟩ := exists_of_weighted_class_equation w m hr hD hu hd
  exact le_of_class_equation f hI hsum h1 hf

section Center
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option maxHeartbeats 270000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
local notation "L" => SimpleClass (Center C)

/-- The class equation in FP dimensions for the unit of an arbitrary fusion category. -/
theorem FusionCenter.Restriction.vacuum_class_equation [Fintype (SimpleClass C)] [Fintype L] :
    fusionGlobalFPDim (C := C) ℂ = ∑ b : L, (vacuum b : ℝ) * fusionFPDim ℂ b.rep := by
  have eq := fpDim_centralInductionObj (k := ℂ) (𝟙_ C)
  rw [fpDim_center_underlying, fusionFPDim_unit, mul_one, fusionFPDim_sum_simples] at eq
  simpa only [vacuum_induction] using eq.symm

private theorem nat_value_of_positive {x : ℝ} (hx : 0 < x) (hi : ∃ n : ℤ, x = n) :
    ∃ m : ℕ, x = m := by
  obtain ⟨n,rfl⟩ := hi
  have h : 0 < n := by exact_mod_cast hx
  exact ⟨n.toNat, by exact_mod_cast (Int.toNat_of_nonneg h.le).symm⟩

/-- Each constituent of an object of natural FP dimension also has
natural FP dimension. -/
theorem nat_fpDim_constituent [Fintype (SimpleClass C)] {D : ℕ} {X : C}
    (h : fusionFPDim ℂ X = D) (i : SimpleClass C)
    (hi : Module.finrank ℂ (i.rep ⟶ X) ≠ 0) : ∃ m : ℕ, fusionFPDim ℂ i.rep = m :=
  nat_value_of_positive (fusionFPDim_rep_pos ℂ i)
    (integral_fpDim_constituent ℂ (X := X) ⟨D, by rw [Int.cast_natCast, h]⟩ i hi)

/-- A natural simple dimension in the center divides the natural global
dimension of the base, regardless of its vacuum multiplicity. -/
theorem FusionCenter.Restriction.simple_fpDim_dvd [Fintype (SimpleClass C)]
    {D m : ℕ} (hD : fusionGlobalFPDim (C := C) ℂ = D) (b : L)
    (hm : fusionFPDim ℂ b.rep = m) : m ∣ D := by
  let := SimpleClass.fintype ℂ (Center C)
  have hw : IsWeaklyIntegralFusion (C := C) ℂ := ⟨D, by rw [Int.cast_natCast, hD]⟩
  obtain ⟨p,hs⟩ := BalancedCover.spherical_of_weaklyIntegral C hw
  have hz : fusionGlobalFPDim (C := Center C) ℂ = ((D ^ 2 : ℕ) : ℝ) := by
    rw [globalFPDim_center_of_fusion, hD, Nat.cast_pow]
  have hwz : IsWeaklyIntegralFusion (C := Center C) ℂ := ⟨(D ^ 2 : ℕ), by rw [Int.cast_natCast, hz]⟩
  apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  exact modular_square_dvd_global (C := Center C) _ (centerRibbon_isModular p hs) hwz b hz
    (by rw [hm,Nat.cast_pow])

/-- Every simple central object above the unit has positive integral FP dimension
dividing the FP dimension of the base. -/
theorem FusionCenter.Restriction.vacuum_fpDim_dvd [Fintype (SimpleClass C)]
    {D : ℕ} (hD : fusionGlobalFPDim (C := C) ℂ = D) (b : L) (hb : vacuum b ≠ 0) :
    ∃ m : ℕ, fusionFPDim ℂ b.rep = m ∧ m ∣ D := by
  let := SimpleClass.fintype ℂ (Center C)
  have hu : fusionFPDim ℂ (centralInductionObj ℂ (𝟙_ C)) = D := by
    rw [← fpDim_center_underlying, fpDim_centralInductionObj, fusionFPDim_unit, mul_one, hD]
  have hb' : Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) ≠ 0 :=
    (vacuum_induction b).trans_ne hb
  obtain ⟨m,hm⟩ := nat_fpDim_constituent (C := Center C) hu b hb'
  exact ⟨m,hm,simple_fpDim_dvd hD b hm⟩

/-- The list of dimensions above the vacuum, repeated with multiplicity,
has length at most the rank, contains one and consists of divisors of the
global dimension. No braiding or pivotal structure is required. -/
theorem FusionCenter.Restriction.exists_class_equation {D : ℕ}
    (hD : fusionGlobalFPDim (C := C) ℂ = D) :
    ∃ (n : ℕ) (f : Fin n → ℕ), n ≤ Nat.card (SimpleClass C) ∧ D = ∑ i, f i ∧
      (∃ i, f i = 1) ∧ ∀ i, 0 < f i ∧ f i ∣ D := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  have each (b : L) : ∃ m : ℕ, vacuum b ≠ 0 → fusionFPDim ℂ b.rep = m ∧ m ∣ D := by
    by_cases hb : vacuum b = 0
    · exact ⟨0, fun h => (h hb).elim⟩
    obtain ⟨m,hm⟩ := vacuum_fpDim_dvd hD b hb
    exact ⟨m, fun _ => hm⟩
  choose m hm using each
  apply exists_of_weighted_class_equation vacuum m (by rw [vacuum_norm])
  · apply Nat.cast_injective (R := ℝ)
    rw [← hD, vacuum_class_equation, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : vacuum b = 0
    · simp [hb]
    rw [Nat.cast_mul, (hm b hb).1]
  · let u : L := fusionUnitClass ℂ
    have hu : vacuum u ≠ 0 := by rw [show vacuum u = 1 from vacuum_unit (C := C)]; exact one_ne_zero
    have h := (hm u hu).1
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit] at h
    exact ⟨u,hu,by exact_mod_cast h.symm⟩
  · intro b hb
    have h := fusionFPDim_rep_pos ℂ b
    rw [(hm b hb).1] at h
    exact ⟨by exact_mod_cast h, (hm b hb).2⟩

/-- The global dimension of a complex weakly integral fusion category is
bounded by its rank alone. No braiding or pivotal structure is required. -/
theorem weaklyIntegral_globalFPDim_le_of_rank_le {r : ℕ}
    (hw : IsWeaklyIntegralFusion (C := C) ℂ) (hr : Nat.card (SimpleClass C) ≤ r) :
    fusionGlobalFPDim (C := C) ℂ ≤ weaklyIntegralDimensionBound r := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨D,hD⟩ := nat_value_of_positive (fusionGlobalFPDim_pos (C := C)) hw
  obtain ⟨n,f,hn,hf,hu,hd⟩ := exists_class_equation hD
  rw [hD,Nat.cast_le]
  exact le_of_class_equation f (hn.trans hr) hf hu hd
end Center

/-- Finite dimension spectrum, also for large Hom universes. -/
theorem finite_weaklyIntegral_dimensions_of_rank_le {r : ℕ} {I : Type w} {C : I → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, FusionCategory ℂ (C i)]
    (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ r) :
    (Set.range fun i => fusionGlobalFPDim (C := C i) ℂ).Finite := by
  apply ((Set.finite_Iic (weaklyIntegralDimensionBound r)).image (Nat.cast : ℕ → ℝ)).subset
  rintro _ ⟨i,rfl⟩
  let := SimpleClass.fintype ℂ (C i)
  obtain ⟨D,hD⟩ := nat_value_of_positive (fusionGlobalFPDim_pos (C := C i)) (hw i)
  have h := weaklyIntegral_globalFPDim_le_of_rank_le (hw i) (hr i)
  rw [hD,Nat.cast_le] at h
  exact ⟨D,h,hD.symm⟩

section Family
variable {I : Type w} (C : I → Type u) [∀ i, Category.{v} (C i)] [∀ i, FusionCategory ℂ (C i)]

/-- Bounded rank gives a finite list of tensor representatives among the
members of any weakly integral family. -/
theorem finite_weaklyIntegral_tensor_family {r : ℕ}
    (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ r) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal :=
  finite_tensor_family_of_bounded_dimension ℂ C fun i =>
    weaklyIntegral_globalFPDim_le_of_rank_le (hw i) (hr i)

variable {C} [∀ i, BraidedCategory (C i)]

/-- The ribbon structures on such a family also have finitely many classes. -/
theorem finite_weaklyIntegral_ribbon_family (p : ∀ i, RibbonStructure (C i)) {r : ℕ}
    (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ r) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (p j) (p i) := by
  obtain ⟨T,ht⟩ := finite_weaklyIntegral_tensor_family C hw hr
  exact RibbonStructure.finite_family_of_tensor_representatives ℂ p T ht

/-- Weak integrality and a rank bound suffice for finiteness up to
linear ribbon equivalence, including degenerate braidings. -/
theorem finite_weaklyIntegral_ribbon_quotient (p : ∀ i, RibbonStructure (C i)) {r : ℕ}
    (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ r) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ p)) := by
  obtain ⟨T,ht⟩ := finite_weaklyIntegral_ribbon_family p hw hr
  exact RibbonStructure.finite_quotient_of_representatives ℂ p T ht

end Family
end CatLib
