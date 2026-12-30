/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:18:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusUniqueness
public import CatLib.HopfAlgebra.Quantum.FrobeniusExact
public import CatLib.HopfAlgebra.Quantum.RestrictedGap

/-! # Descending a simple highest-weight module through Frobenius

When the highest weight is divisible by the period, every ordinary
lowering of the top vector is itself highest. Such a vector would
generate only lower degrees, so it must vanish. The small augmentation
ideal now kills the whole module by normality.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory Hopf Coalgebra Finset
open scoped Pointwise
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
    {a : ι → ℤ} {X : WeightModule D} [Simple X] {x : X.obj.V}
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
local notation "S" => Specialized D
local notation "Ψ" => X.obj.ρ
local notation "Fr" => frobeniusProjection D odd hl hp

omit [CharZero k] in
theorem WeightModule.IntegralWeight.irreducible (hi : X.IntegralWeight a x) (hn : x ≠ 0) :
    IsIrreducibleRep X.obj.ρ := by
  refine ⟨⟨x,0,hn⟩,fun V hV => or_iff_not_imp_left.mpr fun h => ?_⟩
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨r,rfl⟩ := (hi.generates hn).cyclic v nv w
  exact hV r v hv

variable [Fintype ι] (hc : D.toCartanDatum.IsFiniteType)

include hc odd hl hp in
/-- Two simple integral modules of the same highest weight admit a pointed intertwiner. -/
theorem Highest.integral_equiv (hx : Highest D X.obj a x) (nx : x ≠ 0)
    (ix : X.IntegralWeight a x) {Y : WeightModule D} [Simple Y] {y : Y.obj.V}
    (hy : Highest D Y.obj a y) (ny : y ≠ 0) (iy : Y.IntegralWeight a y)
    (ha : 0 ≤ a) :
    ∃ e : X.obj.V ≃ₗ[k] Y.obj.V, e x = y ∧ IsRepHom X.obj.ρ Y.obj.ρ e.toLinearMap := by
  refine Highest.equiv_of_period odd hl hp hx nx ix hy ?_ hc (iy.irreducible ny) ny
  intro i
  have e : a i + 0 = ((a i).toNat : ℤ) := by rw [add_zero, Int.toNat_of_nonneg (ha i)]
  exact ⟨_,ix.binomial i 0 _ l e,iy.binomial i 0 _ l e⟩

private theorem descend_alg {L A B C : Type*} [Field L] [Ring A] [Ring B] [Ring C]
    [Algebra L A] [Algebra L B] [Algebra L C]
    (f : A →ₐ[L] B) (hf : Function.Surjective f) (g : A →ₐ[L] C)
    (ker : ∀ z, f z = 0 → g z = 0) :
    ∃ p : B →ₐ[L] C, p.comp f = g := by
  have surj : Function.Surjective f.toLinearMap := hf
  have h : LinearMap.ker f.toLinearMap ≤ LinearMap.ker g.toLinearMap := fun z hz => ker z hz
  let p := LinearMap.liftOfSurjective surj ⟨g.toLinearMap,h⟩
  have ep (a : A) : p (f a) = g a := LinearMap.equivOfSurjective_apply surj h (m := a)
  refine ⟨AlgHom.ofLinearMap p (by simpa using ep 1) ?_, AlgHom.ext ep⟩
  intro x y
  obtain ⟨a,rfl⟩ := hf x
  obtain ⟨b,rfl⟩ := hf y
  rw [← map_mul,ep,map_mul,ep,ep]

omit [CharZero k] [Simple X] [Fintype ι] in
private theorem lower_highest_of_le (hx : Highest D X.obj a x) (i : ι) (n : ℕ)
    (kill : ∀ m, 0 < m → m ≤ n → Ψ (dp D .pos i m) (Ψ (dp D .neg i n) x) = 0) :
    Highest D X.obj (a + displacement D .neg i n) (Ψ (dp D .neg i n) x) := by
  refine ⟨hasWeight_dp D hx.weight _ _ _, ?_⟩
  intro j m hm
  by_cases h : j = i
  · subst j
    by_cases e : m ≤ n
    · exact kill m hm e
    rw [← Module.End.mul_apply, ← map_mul, dp_straightening, map_sum, LinearMap.sum_apply]
    refine sum_eq_zero fun r hr => ?_
    rw [mem_range] at hr
    rw [map_mul, Module.End.mul_apply, hx.killed i _ (by omega), map_zero]
  · rw [← Module.End.mul_apply, ← map_mul, dp_cross D h, map_mul,
      Module.End.mul_apply, hx.killed _ _ hm, map_zero]

section
variable {d : ι → ℕ}
local notation "μ" => (fun i => (d i : ℤ))
include odd hl hp hc

private theorem lower_of_primitive (hx : Highest D X.obj μ x)
    (nx : x ≠ 0) (ix : X.IntegralWeight μ x) (i : ι) {n : ℕ} (hn : 0 < n)
    (h : Highest D X.obj (μ + displacement D .neg i n) (Ψ (dp D .neg i n) x)) :
    Ψ (dp D .neg i n) x = 0 := by
  classical
  let y := Ψ (dp D .neg i n) x
  have py : X.p.proj (μ + displacement D .neg i n) y = y := X.proj_dp_of_proj ix.proj _ _ _
  have tor (t : S) (ht : t ∈ toralPart D) : ∃ c : k, Ψ t y = c • y := by
    obtain ⟨u,hu,eu⟩ := (toralPart_slide D .neg i n ht).1
    have per (j : ι) : ∃ c : k, Ψ (toralBinomial D j 0 l) x = c • x :=
      ⟨_,ix.binomial j 0 _ l (add_zero _)⟩
    choose f hf using hx.binomial_scalar odd hl hp per
    let ch : TopCharacter D X.obj μ x := ⟨hx,f,hf,fun j c t n e =>
      smul_left_injective k nx ((hf j c t).symm.trans (ix.binomial j c n t e))⟩
    obtain ⟨c,hc⟩ := ch.toral_scalar u hu
    unfold y
    exact ⟨c,by rw [← Module.End.mul_apply, ← map_mul, eu, map_mul, Module.End.mul_apply,
      hc,map_smul]⟩
  by_contra ne
  obtain ⟨r,er⟩ := X.cyclic py ne x
  obtain ⟨f,hf,ef⟩ := h.negative_of_toral tor r
  have nz : X.p.proj μ (Ψ f y) ≠ 0 := by
    change Ψ f y = Ψ r y at ef
    rw [ef,er,ix.proj]
    exact nx
  obtain ⟨v,hv,e⟩ := GradedHighest.below_of_proj py hf μ nz
  have eq : D.toWeight v = D.toWeight (-((n : ℤ) • Pi.single i 1)) := by
    rw [CartanDatum.toWeight_neg, CartanDatum.toWeight_smul, CartanDatum.toWeight_single]
    have eΔ : displacement D .neg i n = -((n : ℤ) • D.simpleRoot i) := by
      ext j; simp [displacement,CartanDatum.simpleRoot]
    rw [← eΔ]
    exact (add_left_cancel (show μ + D.toWeight v = μ + displacement D .neg i n from
      eq_sub_iff_add_eq.mp e))
  have bad := hv i
  rw [hc.toWeight_injective eq] at bad
  simp [hn.ne'] at bad

/-- In a simple module a nonzero integral highest vector of dominant weight
automatically satisfies the negative divided-power string bounds. -/
theorem Highest.toGradedHighest_of_integral (hx : Highest D X.obj μ x)
    (nx : x ≠ 0) (ix : X.IntegralWeight μ x) : GradedHighest d X x := by
  refine ⟨⟨hx,?_⟩,nx,ix.proj⟩
  intro i n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine lower_of_primitive odd hl hp hc hx nx ix i (by omega : 0 < n)
      (lower_highest_of_le hx i n ?_)
    intro m hm hmn
    rw [hx.straighten i hmn]
    by_cases hnm : n-m ≤ d i
    · rw [ix.binomial i ((m:ℤ)-n) (d i-(n-m)) m (by omega),
        quantumChoose_eq_zero _ (by omega), zero_smul, map_zero]
    · have per (j : ι) : ∃ c : k, Ψ (toralBinomial D j 0 l) x = c • x :=
        ⟨_,ix.binomial j 0 _ l (add_zero _)⟩
      obtain ⟨c,hc⟩ := hx.binomial_scalar odd hl hp per i ((m:ℤ)-n) m
      rw [hc,map_smul,ih (n-m) (by omega) (by omega),smul_zero]

end

namespace GradedHighest
variable {b : ι → ℕ} (hx : GradedHighest (l • b) X x)
  (hi : X.HasIntegralWeights)
local notation "μ" => (fun i => ((l • b) i : ℤ))

include hx hp in
omit [CharZero k] [Simple X] [Fintype ι] in
private theorem fixed (i : ι) : Ψ (specialize D (torus D i)) x = x := by
  rw [hx.weight, show (μ) i = (l : ℤ) * b i by simp, period_weight D hp, one_smul]

include hx hp odd hl hc hi in
theorem lower_one_zero (i : ι) : Ψ (dp D .neg i 1) x = 0 := by
  refine lower_of_primitive odd hl hp hc hx.toHighest hx.ne_zero (hi _ _ hx.proj) i one_pos
    (lower_highest_of_le hx.toHighest i 1 ?_)
  intro n hn h
  have e : n = 1 := by omega
  subst n
  rw [show (1:ℕ) = 0+1 from rfl, hx.toHighest.raise D i 0, Nat.cast_zero, sub_zero,
    quantumInteger, zpow_neg, show (((l • b) i) : ℤ) = (l : ℤ) * b i by simp,
    zpow_mul, zpow_natCast _ l, (IsPrimitiveRoot.coe_units_iff.mpr (hp i)).pow_eq_one,
    one_zpow, inv_one, sub_self, zero_div, zero_smul]

include hx hp odd hl hc hi

private theorem trivial_small {r : S} (hr : r ∈ small D) :
    Ψ r x = counit (R := k) r • x := by
  obtain ⟨z,rfl⟩ := hr
  change Ψ (fromOrdinary D z) x = counit (R := k) (fromOrdinary D z) • x
  induction ((adjoin_range_gen D).ge ⟨⟩ : z ∈ Algebra.adjoin k (Set.range (QuantumGroup.gen D)))
      using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨g,rfl⟩ := hz
    rw [fromOrdinary_gen]
    change Ψ (generator D g) x = specializedAugmentation D (generator D g) • x
    rw [augmentation_generator]
    cases g with
    | E i => exact (hx.killed i 1 one_pos).trans (zero_smul k x).symm
    | F i => exact (hx.lower_one_zero odd hl hp hc hi i).trans (zero_smul k x).symm
    | K i => exact (hx.fixed hp i).trans (one_smul k x).symm
    | Kinv i =>
      change Ψ (specialize D (torusInv D i)) x = (1 : k) • x
      have e : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
        (generator_relations D).inv_left i
      rw [one_smul]
      nth_rw 1 [← hx.fixed hp i]
      rw [← Module.End.mul_apply, ← map_mul, e, map_one, Module.End.one_apply]
  | algebraMap c =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add u v _ _ hu hv =>
    rw [map_add,map_add,map_add,LinearMap.add_apply,hu,hv,add_smul]
  | mul u v _ _ hu hv =>
    rw [map_mul,map_mul,Module.End.mul_apply,hv,map_smul,hu,
      smul_smul,mul_comm,Bialgebra.counit_mul]

variable (hedge : ∀ i j, i ≠ j → D.mult i j < l)
include hedge

theorem factors_through_frobenius :
    ∃ σ : UniversalEnvelopingAlgebra k (quotientLie D) →ₐ[k] Module.End k X.obj.V,
      σ.comp (Fr).toAlgHom = X.obj.ρ := by
  refine descend_alg (Fr).toAlgHom (frobeniusProjection_surjective D odd hl hp) X.obj.ρ ?_
  intro z hz
  change Fr z = 0 at hz
  change Ψ z = 0
  apply LinearMap.ext
  intro v
  obtain ⟨t,rfl⟩ := X.cyclic hx.proj hx.ne_zero v
  change Ψ z (Ψ t x) = 0
  rw [← Module.End.mul_apply, ← map_mul]
  have ht : Fr (z*t) = 0 := by rw [map_mul,hz,zero_mul]
  rw [frobeniusProjection_eq_zero, ← periodIdeal_one, ← reduce_eq_zero,
    reduce_one_eq_zero_iff_left D odd hl hp hedge] at ht
  refine Submodule.mul_induction_on (C := fun w => Ψ w x = 0) ht ?_ ?_
  · intro a _ y hy
    rw [map_mul, Module.End.mul_apply, hx.trivial_small odd hl hp hc hi hy.1,
      show counit (R := k) y = 0 from hy.2, zero_smul, map_zero]
  · intro u v hu hv
    rw [map_add, LinearMap.add_apply,hu,hv,add_zero]

/-- A simple integral module of highest weight ℓb supplies a finite-dimensional
simple module for the quotient primitives of highest weight b. -/
theorem exists_periodHighest :
    ∃ (Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (quotientLie D))) (y : Y.V),
      PeriodHighest D odd hl hp b Y y ∧ y ≠ 0 ∧ IsIrreducibleRep Y.ρ := by
  obtain ⟨σ,hs⟩ := hx.factors_through_frobenius odd hl hp hc hi hedge
  let Y : FiniteModuleRep k (UniversalEnvelopingAlgebra k (quotientLie D)) :=
    { V := X.obj.V, ρ := σ }
  have ix := hi _ _ hx.proj
  have irre := ix.irreducible hx.ne_zero
  refine ⟨Y,x,?_,hx.ne_zero,irre.1,fun V hV => irre.2 V ?_⟩
  · intro i
    let e := periodRoot D odd hl hp .pos i
    let f := periodRoot D odd hl hp .neg i
    let p := σ.toLieHom.comp (UniversalEnvelopingAlgebra.ι k)
    have he : p e = Ψ (dp D .pos i l) := by
      change σ (UniversalEnvelopingAlgebra.ι k e) = _
      rw [← frobeniusProjection_period, ← hs]
      rfl
    have hf : p f = Ψ (dp D .neg i l) := by
      change σ (UniversalEnvelopingAlgebra.ι k f) = _
      rw [← frobeniusProjection_period, ← hs]
      rfl
    change p ⁅e,f⁆ x = (b i : k) • x ∧ p e x = 0
    rw [LieHom.map_lie, Ring.lie_def, he, hf, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, hx.killed i l (by omega), map_zero, sub_zero, hx.toHighest.diagonal,
      ix.binomial i 0 (b i*l) l (by simp [mul_comm]), quantumChoose_mul_order (hp i) odd hl]
    exact ⟨rfl,rfl⟩
  · intro r v hv
    rw [← hs]
    exact hV (Fr r) v hv

end GradedHighest
end CatLib.QuantumGroup.Lusztig
