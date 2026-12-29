/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:59:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeylFiniteType

/-! # The invariant ring of the weight lattice

Multiplication by the Weyl denominator turns invariant formal characters
into alternating sums. Their coefficients at strictly dominant weights
give the integral coordinates in the Weyl character basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- Invariants in the group ring of the integral weight lattice. -/
def weylInvariants : Subring (AddMonoidAlgebra ℤ (I → ℤ)) where
  carrier := {a | ∀ i, AddMonoidAlgebra.mapDomain (C.simpleReflection i) a = a}
  zero_mem' i := by
    obtain ⟨φ, h⟩ := C.exists_ringHom_mapDomain_simpleReflection i
    rw [← h, map_zero]
  one_mem' i := by
    obtain ⟨φ, h⟩ := C.exists_ringHom_mapDomain_simpleReflection i
    rw [← h, map_one]
  add_mem' {a b} ha hb i := by
    obtain ⟨φ, h⟩ := C.exists_ringHom_mapDomain_simpleReflection i
    rw [← h, map_add, h, h, ha i, hb i]
  neg_mem' {a} ha i := by
    obtain ⟨φ, h⟩ := C.exists_ringHom_mapDomain_simpleReflection i
    rw [← h, map_neg, h, ha i]
  mul_mem' {a b} ha hb i := by
    obtain ⟨φ, h⟩ := C.exists_ringHom_mapDomain_simpleReflection i
    rw [← h, map_mul, h, h, ha i, hb i]

omit [Fintype I] in
theorem mem_weylInvariants_iff (a : AddMonoidAlgebra ℤ (I → ℤ)) :
    a ∈ C.weylInvariants ↔ ∀ w ∈ C.weylGroup, ∀ x, a.coeff (w x) = a.coeff x := by
  constructor
  · intro ha w hw x
    refine C.weylGroup_induction (p := fun g => a.coeff (g x) = a.coeff x) rfl ?_ hw
    intro i g _ ih
    rw [LinearEquiv.mul_apply, C.simpleReflectionEquiv_apply,
      ← C.coeff_mapDomain_simpleReflection, ha i, ih]
  · intro ha i
    apply AddMonoidAlgebra.coeff_injective
    ext z
    rw [C.coeff_mapDomain_simpleReflection, ← C.simpleReflectionEquiv_apply]
    exact ha _ (C.simpleReflectionEquiv_mem i) z

variable {C}

theorem IsFiniteType.weylAlternant_skew (hC : C.IsFiniteType) (x : I → ℤ) (i : I) :
    AddMonoidAlgebra.mapDomain (C.simpleReflection i) (C.weylAlternant x) =
      -C.weylAlternant x := by
  classical
  have := hC.finite_weylGroup
  let := Fintype.ofFinite C.weylGroup
  let s : C.weylGroup := ⟨C.simpleReflectionEquiv i, C.simpleReflectionEquiv_mem i⟩
  obtain ⟨φ, hφ⟩ := C.exists_ringHom_mapDomain_simpleReflection i
  rw [← hφ, weylAlternant, finsum_eq_sum_of_fintype, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft s), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hφ, AddMonoidAlgebra.mapDomain_single, Equiv.coe_mulLeft, Subgroup.coe_mul,
    LinearEquiv.mul_apply, map_mul]
  simp [s, C.simpleReflectionEquiv_apply, C.det_simpleReflectionEquiv]

theorem IsFiniteType.weylCharacter_mem (hC : C.IsFiniteType) (x : I → ℤ) :
    C.weylCharacter x ∈ C.weylInvariants := by
  intro i
  obtain ⟨φ, hφ⟩ := C.exists_ringHom_mapDomain_simpleReflection i
  have h := congrArg φ (hC.weylAlternant_rho_mul_weylCharacter x)
  rw [map_mul, hφ, hφ, hφ, hC.weylAlternant_skew, hC.weylAlternant_skew,
    neg_mul, neg_inj, ← hC.weylAlternant_rho_mul_weylCharacter x] at h
  exact mul_left_cancel₀ hC.weylAlternant_rho_ne_zero h

omit [Fintype I] in
private theorem shifted_pos {x : I → ℤ} (hx : 0 ≤ x) (i : I) : 0 < (x + C.rho) i := by
  have h : 0 ≤ x i := hx i
  simp only [Pi.add_apply, rho]
  omega

/-- A Weyl orbit meets the dominant chamber in at most one point. -/
theorem IsFiniteType.eq_of_dominant_orbit (hC : C.IsFiniteType)
    {x y : I → ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) (he : w x = y) : x = y := by
  obtain ⟨u, hu, eu⟩ := hC.weylLowers x hx w hw
  obtain ⟨v, hv, ev⟩ := hC.weylLowers y hy w⁻¹ (inv_mem hw)
  rw [he] at eu
  rw [show w⁻¹ y = x by rw [← he, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]] at ev
  have h : u + v = 0 := hC.toWeight_injective (by
    rw [C.toWeight_add, C.toWeight_zero]
    linear_combination (norm := abel) eu + ev)
  have h' : u = 0 := le_antisymm (by simpa [h] using le_add_of_nonneg_right (a := u) hv) hu
  rw [h', C.toWeight_zero, sub_zero] at eu
  exact eu.symm

/-- A shifted dominant alternant has only its leading coefficient in the open chamber. -/
theorem IsFiniteType.coeff_weylAlternant_shift [DecidableEq (I → ℤ)]
    (hC : C.IsFiniteType) {x y : I → ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (C.weylAlternant (x + C.rho)).coeff (y + C.rho) = if x = y then 1 else 0 := by
  split_ifs with h
  · subst y
    exact coeff_weylAlternant_self hC hC.weylLowers (shifted_pos hx)
  classical
  have := hC.finite_weylGroup
  let := Fintype.ofFinite C.weylGroup
  rw [weylAlternant, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
  intro e
  exact h (add_right_cancel (hC.eq_of_dominant_orbit
    (fun i => (shifted_pos hx i).le) (fun i => (shifted_pos hy i).le) w.2 e))

/-- Coefficient of the shifted weight after multiplication by the Weyl denominator. -/
def weylMultiplicity (C : CartanDatum I) (x : I → ℤ) :
    AddMonoidAlgebra ℤ (I → ℤ) →ₗ[ℤ] ℤ where
  toFun a := (C.weylAlternant C.rho * a).coeff (x + C.rho)
  map_add' _ _ := by rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' _ _ := by rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]; rfl

theorem IsFiniteType.weylMultiplicity_character [DecidableEq (I → ℤ)]
    (hC : C.IsFiniteType) {x y : I → ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C.weylMultiplicity x (C.weylCharacter y) = if y = x then 1 else 0 := by
  change (C.weylAlternant C.rho * C.weylCharacter y).coeff _ = _
  rw [hC.weylAlternant_rho_mul_weylCharacter, hC.coeff_weylAlternant_shift hy hx]

/-- Invariant formal characters are determined by their dominant multiplicities. -/
theorem IsFiniteType.ext_weylMultiplicity (hC : C.IsFiniteType)
    {a b : AddMonoidAlgebra ℤ (I → ℤ)} (ha : a ∈ C.weylInvariants)
    (hb : b ∈ C.weylInvariants)
    (he : ∀ x : I → ℤ, 0 ≤ x → C.weylMultiplicity x a = C.weylMultiplicity x b) :
    a = b := by
  let E := C.weylAlternant C.rho * (a - b)
  have hs (i : I) : AddMonoidAlgebra.mapDomain (C.simpleReflection i) E = -E := by
    obtain ⟨φ, hφ⟩ := C.exists_ringHom_mapDomain_simpleReflection i
    dsimp only [E]
    rw [← hφ, map_mul, map_sub, hφ, hφ, hφ, ha i, hb i, hC.weylAlternant_skew, neg_mul]
  have hz (y : I → ℤ) (hy : ∀ i, 0 ≤ y i) : E.coeff y = 0 := by
    by_cases hw : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hw
      have h := C.coeff_simpleReflection (hs i) y
      rw [simpleReflection, hi, zero_smul, sub_zero] at h
      omega
    have hx : 0 ≤ y - C.rho := by
      intro i
      have := (not_exists.mp hw) i
      simp only [Pi.zero_apply, Pi.sub_apply, rho]
      exact sub_nonneg.mpr (Int.add_one_le_iff.mpr (lt_of_le_of_ne (hy i) (Ne.symm this)))
    have h : C.weylMultiplicity (y - C.rho) (a - b) = 0 := by
      rw [map_sub, he _ hx, sub_self]
    change E.coeff (y - C.rho + C.rho) = 0 at h
    rwa [sub_add_cancel] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show E = 0 from ?_)).resolve_left hC.weylAlternant_rho_ne_zero
  apply AddMonoidAlgebra.coeff_injective
  ext z
  obtain ⟨w, hw, h⟩ := hC.exists_weylGroup_apply_nonneg z
  have he := hz (w z) h
  rw [C.coeff_apply_of_skew hs hw] at he
  exact (mul_eq_zero.mp he).resolve_left (Units.ne_zero _)

/-- Integral Weyl character expansion of every invariant. -/
theorem IsFiniteType.exists_weylCharacter_expansion (hC : C.IsFiniteType)
    {a : AddMonoidAlgebra ℤ (I → ℤ)} (ha : a ∈ C.weylInvariants) :
    ∃ s : Finset {x : I → ℤ // 0 ≤ x},
      a = ∑ x ∈ s, C.weylMultiplicity x.val a • C.weylCharacter x.val := by
  classical
  let t := (C.weylAlternant C.rho * a).coeff.support
  let shift := fun x : {x : I → ℤ // 0 ≤ x} => x.val + C.rho
  have hi : Function.Injective shift := fun _ _ e => Subtype.ext (add_right_cancel e)
  let s := (t.finite_toSet.preimage hi.injOn).toFinset
  refine ⟨s, hC.ext_weylMultiplicity ha (Subring.sum_mem _ fun x _ =>
    Subring.zsmul_mem _ (hC.weylCharacter_mem _) _) ?_⟩
  intro x hx
  rw [map_sum]
  simp only [map_smul, hC.weylMultiplicity_character hx (Subtype.property _),
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have eq (y : {x : I → ℤ // 0 ≤ x}) : y.val = x ↔ y = ⟨x, hx⟩ :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp only [eq, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp only [s, t, shift, Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe,
      Finsupp.mem_support_iff, not_not] at hm
    exact hm

/-- Dominant Weyl characters are integrally independent. -/
theorem IsFiniteType.linearIndependent_weylCharacter (hC : C.IsFiniteType) :
    LinearIndependent ℤ (fun x : {x : I → ℤ // 0 ≤ x} => C.weylCharacter x.val) := by
  classical
  refine linearIndependent_iff'.mpr fun s a h x hx => ?_
  have e := congrArg (C.weylMultiplicity x.val) h
  rw [map_sum, map_zero] at e
  simp only [map_smul, hC.weylMultiplicity_character x.property (Subtype.property _),
    smul_eq_mul, mul_ite, mul_one, mul_zero, Subtype.val_inj, Finset.sum_ite_eq', hx,
    ite_true] at e
  exact e

end CatLib.QuantumGroup.CartanDatum
