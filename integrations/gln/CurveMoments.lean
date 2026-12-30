/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:35:21 +08:00
-/
import integrations.gln.PointCurves
import CatLib.FusionCategory.Frobenius.MomentFormula

/-! # A point sum as an additive map on all Frobenius moments

A point of degree m on a fiber whose constants have degree d has
degree dm in the total space. The sum uses positive powers and is
normalized to the alternating trace in degrees zero and one.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open HE HR Module adicCocycles

variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ t q d : ℕ} [Fact ℓ.Prime] [Fact p.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl t} {ρ : Representation ℂ A V}
  {i : M →* A} {C : AffineCurve i p} {D : Set (A × ℕ)} {R : ℝ}

def overDegree (D : Set (A × ℕ)) (d : ℕ) : Set (A × ℕ) :=
  {x | (x.1,d*x.2) ∈ D}

omit [Group A] [TopologicalSpace A] in
theorem overDegree_one (D : Set (A × ℕ)) : overDegree D 1 = D := by
  ext x
  simp [overDegree]

omit [TopologicalSpace A] in
theorem scaled (d : ℕ) (b : BoundedOver D ρ R) : BoundedOver (overDegree D d) ρ (R^d) := by
  intro a n m z hz
  rw [← pow_mul]
  exact b a (d*n) m z hz

namespace AffineCurve

variable (h : C.Points (overDegree D d)) (F : C.Constants) (hp : ℓ ≠ p)
local notation "Ω" => PlaceOrbitQuotient (⊤ : Subgroup (GK C.K))

def markedPoint (h : C.Points (overDegree D d)) (hp : ℓ ≠ p)
    (o : Ω) (m : IsPlaceOff C.Z o.out) : D :=
  let e := h.mem m (C.frobAt hp _ m.1).1
  ⟨(C.map (fr p ⊤ o.out),d*e.choose),e.choose_spec⟩

def indices (F : C.Constants) (hp : ℓ ≠ p) (n : ℕ+) : Finset Ω :=
  (C.finite_points hp (F.r*n.val) (Nat.mul_pos F.pos n.pos)).toFinset

theorem index_mem {n : ℕ+} (o : indices F hp n) :
    IsPlaceOff C.Z o.val.out ∧ dg p ⊤ o.val.out ∣ F.r*n.val := by
  have m := o.property
  simp only [indices, Set.Finite.mem_toFinset] at m
  exact m

def exponent (F : C.Constants) (hp : ℓ ≠ p) {n : ℕ+} (o : indices F hp n) : ℕ+ :=
  ⟨F.r*n.val / dg p ⊤ o.val.out,
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos F.pos n.pos) (index_mem _ _ o).2)
      (C.frobAt hp _ (index_mem _ _ o).1.1).2⟩

def sumMap (h : C.Points (overDegree D d)) (F : C.Constants) (hp : ℓ ≠ p) :
    PointSumMap D where
  toFun f n := (∑ o : indices F hp n, (dg p ⊤ o.val.out : ℂ) *
    f (markedPoint h hp o.val (index_mem _ _ o).1) (exponent F hp o)) /
      F.r / (Nat.card C.k : ℂ)^n.val
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add,Finset.sum_add_distrib,add_div]

omit [FiniteDimensional ℂ V] in
theorem moment_sum (n : ℕ+) :
    sumMap h F hp (pointMoments D ρ) n =
      F.total (fun g => character ρ g⁻¹) n.val / (Nat.card C.k : ℂ)^n.val := by
  have e : C.pointSum (fun g => character ρ g⁻¹) (F.r*n.val) =
      ∑ o ∈ indices F hp n, (dg p ⊤ o.out : ℂ) *
        character ρ (C.map ((fr p ⊤ o.out)⁻¹ ^ (F.r*n.val / dg p ⊤ o.out)))⁻¹ :=
    finsum_mem_eq_finite_toFinset_sum _ (C.finite_points hp _ (Nat.mul_pos F.pos n.pos))
  rw [Constants.total,e,← Finset.sum_attach]
  simp only [sumMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,pointMoments,markedPoint,
    exponent,map_pow,map_inv,← inv_pow,inv_inv]
  rfl

variable [CompactSpace A] [T2Space A] [IsTopologicalGroup A] [CompactSpace M] [T2Space M]
  (N : NormalInclusion i)

theorem moment_trace (ht : t ≠ p) (c : PlaceContinuous κ.toRingHom ρ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))] (n : ℕ+) :
    sumMap h F hp (pointMoments D ρ) n =
      LinearMap.trace ℂ _ (C.h0 N ρ F ^ n.val) - LinearMap.trace ℂ _ (C.h1 N c F ^ n.val) := by
  rw [moment_sum,F.trace ht N c (compact_coefficients c) n n.pos]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

/-- The normalized sums detect the leading invariant spectrum, using the
same point indices for all coefficient places. -/
theorem recovers (tests : C.Points D) (b : M) (ht : t ≠ p) :
    N.Recovers κ.toRingHom (sumMap (D := D) (d := 1)
      (by rw [overDegree_one]; exact tests : C.Points (overDegree D 1)) F hp)
      (i b * C.map F.lift) := by
  intro V _ _ _ ρ c R hr bound
  have := C.finite_first N ht c (compact_coefficients c)
  have u := tests.bound ht bound
  have gt : 1 < (Nat.card C.k : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := C.k))
  rw [NormalInclusion.invariantRoots,map_mul,N.h0_trivial,one_mul]
  refine LeadingTerms.alternating (zero_not_root ((Group.isUnit (C.map F.lift)).map
    (N.coefficients ρ).h0)) (F.invariant_bound N ht hr.le u)
    (Y := (C.h1 N c F).charpoly.roots)
    ⟨zero_not_root ((Group.isUnit (C.map F.lift)).map
      ((N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous))),?_⟩ ?_
  · intro z hz
    have w := F.weight_bound N ht c (compact_coefficients c) hr.le u _ hz
    by_contra! le
    have k := mul_lt_mul_of_pos_right gt (pow_pos hr 2)
    rw [one_mul] at k
    exact k.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le le _)
      (Nat.cast_nonneg _)).trans w)
  intro n
  rw [moment_trace _ _ _ N ht c,power_trace_roots,power_trace_roots]
  rfl

end AffineCurve

end CatLib.Frobenius.Gln
