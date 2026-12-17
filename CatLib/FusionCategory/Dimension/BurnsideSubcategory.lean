/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:07:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BurnsideLink
public import CatLib.FusionCategory.Grading.PointedCentralizer
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.NumberTheory.PrimeWeightedSum

/-! # The proper subcategory in the proof of EGNO 9.15.2 -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

/-- A non-vacuum row of the modular S-matrix has a nonzero entry away
from the vacuum at a label of dimension prime to any prescribed prime. -/
theorem exists_nonzero_link_prime_to (r : RibbonStructure C) (modular : r.IsModular k)
    (d : SimpleClass C → ℕ) (pos : ∀ l, 0 < d l) (dim : ∀ l, ribbonTrace k r l.rep (𝟙 _) = d l)
    {p : ℕ} (hp : p.Prime) (i : SimpleClass C) (hi : i ≠ fusionUnitClass k) :
    ∃ j, j ≠ fusionUnitClass k ∧ ¬ p ∣ d j ∧ r.sMatrix k i j ≠ 0 := by
  let u := fusionUnitClass (C := C) k
  let x (j : SimpleClass C) := r.sMatrix k i j / (d i : k)
  have dx : (d i : k) ≠ 0 := Nat.cast_ne_zero.mpr (pos i).ne'
  have simpleDim (l) : ribbonSimpleDimensionOver k r l = d l :=
    (ribbonTrace_id_eq_ribbonSimpleDimensionOver k r l).symm.trans (dim l)
  have du : (d u : k) = 1 := (simpleDim u).symm.trans (ribbonDimension_vacuum_over k r)
  have alg (j) : IsIntegral ℤ (x j) := by
    simpa only [x, simpleDim] using hopfLinkRatio_isIntegral_over k r i j
  have vac : (d u : k) * x u = 1 := by
    rw [du,one_mul]
    dsimp [x,u]
    rw [r.sMatrix_comm k i, sMatrix_vacuum_over, simpleDim, div_self dx]
  have total := sMatrix_dimension_sum_over k r modular i
  simp [hi, simpleDim] at total
  have zero : ∑ j, (d j : k) * x j = 0 := by
    simp only [x,mul_div_assoc',←Finset.sum_div]
    simpa only [mul_comm (r.sMatrix k i _),total,zero_div] using congrArg (fun a : k => a / (d i : k)) total
  obtain ⟨j,nu,prime,nz⟩ := exists_prime_to_weight_of_sum_zero p hp u d x alg vac zero
  exact ⟨j,nu,prime,fun h => nz (by simp [x,h])⟩

omit [CharZero k] [Fintype (SimpleClass C)] in
/-- A projectively centralizing pair determines a proper nontrivial
subcategory when the first simple is noninvertible and the second
is different from the unit in a nondegenerate category. -/
theorem exists_proper_of_projectivelyCentralizes (nd : IsMugerNondegenerate C)
    (i j : SimpleClass C) (noninv : ¬ IsTensorInvertible i.rep) (nu : j ≠ fusionUnitClass k)
    (pc : ProjectivelyCentralizes k i.rep j.rep) :
    ∃ S : ClosedSimpleClasses k C, ClosedSimpleClasses.trivial k < S ∧ S < ⊤ := by
  let X := i.rep ⊗ (i.repᘁ : C)
  let P : ObjectProperty C := fun Y => Y = X
  let S := centralizerClasses k P
  have mem : S.mem j := by
    rintro _ rfl
    exact ((projectivelyCentralizes_iff_centralizes_adjoint (k := k) i.rep j.rep).2.mp pc).symm
  refine ⟨S, lt_of_le_of_ne S.trivial_le (fun eq => nu (show (ClosedSimpleClasses.trivial k).mem j from eq ▸ mem)),?_⟩
  apply lt_top_iff_ne_top.mpr
  intro eq
  have tr : braidedCentralizer (⊤ : ObjectProperty C) X := by
    intro Y _
    have hy : S.property Y := by rw [eq,ClosedSimpleClasses.property_top]; trivial
    rw [show S.property = _ from centralizerClasses_property k P] at hy
    exact (hy X rfl).symm
  have e := congrArg ClosedSimpleClasses.property ((isMugerNondegenerate_iff_centralizer_top k).mp nd)
  rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,ClosedSimpleClasses.property_top] at e
  rw [e] at tr
  exact noninv ((tensor_dual_trivial_iff_invertible (k := k) i.rep).mp ((ClosedSimpleClasses.trivial_property X).mp tr))

/-- The first step of EGNO 9.15.2. No ribbon structure is input. -/
theorem exists_proper_of_simple_prime_power {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) ℂ)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (i : SimpleClass C) (hi : fusionFPDim ℂ i.rep = (p^e : ℕ)) :
    ∃ S : ClosedSimpleClasses ℂ C, ClosedSimpleClasses.trivial ℂ < S ∧ S < ⊤ := by
  obtain ⟨r,pr,alternative⟩ := integral_coprime_link integral
  have dims (l : SimpleClass C) : ∃ n : ℕ, fusionFPDim ℂ l.rep = n := by
    obtain ⟨a,h⟩ := integral l.rep
    have za : 0 < a := by exact_mod_cast (h ▸ fusionFPDim_rep_pos ℂ l)
    exact ⟨a.toNat,h.trans (by exact_mod_cast (Int.toNat_of_nonneg za.le).symm)⟩
  choose d hd using dims
  have hpos (l) : 0 < d l := by exact_mod_cast ((hd l) ▸ fusionFPDim_rep_pos ℂ l)
  have hdim (l) : ribbonTrace ℂ r l.rep (𝟙 _) = d l := (pr.dimension l.rep).trans (by exact_mod_cast hd l)
  have large : 1 < fusionFPDim ℂ i.rep := hi ▸ (by exact_mod_cast one_lt_pow₀ hp.one_lt he.ne')
  have nu : i ≠ fusionUnitClass ℂ := by
    rintro rfl
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at large
    exact lt_irrefl _ large
  obtain ⟨j,ju,cp,nz⟩ := exists_nonzero_link_prime_to r
    (r.isModular_iff_isMugerNondegenerate.mpr nd) d hpos hdim hp i nu
  have pc := (alternative i j _ _ hi (hd j) ((hp.coprime_iff_not_dvd.mpr cp).pow_left e)).resolve_right nz
  exact exists_proper_of_projectivelyCentralizes nd i j
    (fun inv => (ne_of_gt large) (fusionFPDim_rep_of_invertible ℂ i inv)) ju pc

end CatLib.FusionCenter
