/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:08:47 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusLine
public import CatLib.HopfAlgebra.Quantum.Cartan.FiniteType
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning

/-! # The top line in a highest-vector orbit

Toral interpolation separates negative words from the top even when
ordinary toral eigenvalues coincide. We only use the character of the
initial vector and need no a priori grading on the module.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type} [Field k] {D : Datum k ι}
    {a : ι → ℤ} {X : FiniteModuleRep k (Specialized D)} {x : X.V}
local notation "R" => X.ρ
local notation "T" => toralBinomial D
local notation "S" => Specialized D

/-- The top character is evaluated on every shifted binomial. -/
structure TopCharacter (D : Datum k ι) (X : FiniteModuleRep k (Specialized D))
    (a : ι → ℤ) (x : X.V) extends Highest D X a x where
  χ : ι → ℤ → ℕ → k
  binomial : ∀ i c t, X.ρ (toralBinomial D i c t) x = χ i c t • x
  value : ∀ i c t (n : ℕ), a i + c = n → χ i c t = quantumChoose (D.param i) n t

namespace TopCharacter
variable (h : TopCharacter D X a x)

private def shift (b : ι → ℤ) (y : X.V) : Prop :=
  (∀ i, R (specialize D (torus D i)) y = weight (D.param i) (a i - b i) • y) ∧
  ∀ i c t, R (T i c t) y = h.χ i (c-b i) t • y

private theorem top : h.shift 0 x :=
  ⟨by simpa [HasWeight] using h.weight, by simpa using h.binomial⟩

private theorem diagonal {b : ι → ℤ} {y : X.V} (hy : h.shift b y)
    {u : S} (hu : u ∈ toralPart D) : ∃ z : k, R u y = z • y := by
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,c,t,rfl⟩
    · exact ⟨_, hy.1 i⟩
    · exact ⟨_, (show HasWeight D X (a-b) y from hy.1).torusInv_apply i⟩
    · exact ⟨_, hy.2 i c t⟩
  | algebraMap r => exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨z,hz⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨z+w, by rw [map_add, LinearMap.add_apply, hz, hw, add_smul]⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨z,hz⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨w*z, by rw [map_mul, Module.End.mul_apply, hw, map_smul, hz, smul_smul]⟩

private def collapsible (x y : X.V) : Prop :=
  ∃ r ∈ toralPart D, R r x = x ∧
    ∀ u ∈ toralPart D, ∃ z : k, R r (R u y) = z • x


private theorem sum_closed {y v : X.V} (hy : collapsible (D := D) (X := X) (x := x) y)
    (hv : collapsible (D := D) (X := X) (x := x) v) :
    collapsible (D := D) (X := X) (x := x) (y+v) := by
  obtain ⟨r,hr,er,hyr⟩ := hy
  obtain ⟨s,hs,es,hvs⟩ := hv
  refine ⟨r*s, mul_mem hr hs, by rw [map_mul, Module.End.mul_apply, es, er], fun t ht => ?_⟩
  obtain ⟨z,hz⟩ := hyr _ (mul_mem hs ht)
  obtain ⟨w,hw⟩ := hvs t ht
  rw [map_mul, Module.End.mul_apply] at hz
  exact ⟨z+w, by rw [map_mul, Module.End.mul_apply, map_add, map_add, map_add, hz,
    hw, map_smul, er, add_smul]⟩

local notation "P" => collapsible (D := D) (X := X) (x := x)

private theorem smul_closed {y : X.V} (hy : P y) (c : k) : P (c • y) := by
  obtain ⟨r,hr,er,hyr⟩ := hy
  refine ⟨r,hr,er, fun t ht => ?_⟩
  obtain ⟨z,hz⟩ := hyr _ ht
  exact ⟨c*z, by rw [map_smul, map_smul, hz, smul_smul]⟩

private theorem collapse_shift {b : ι → ℤ} {y : X.V} (hy : h.shift b y) (hb : b ≠ 0) : P y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  change b i ≠ 0 at hi
  let c := max (-a i) (b i - a i)
  have hn : (a i + c).toNat ≠ (a i + (c - b i)).toNat := by unfold c; omega
  obtain ⟨t,ht⟩ := Function.ne_iff.mp ((choose_injective (D.param i)).ne hn)
  have ne : h.χ i c t - h.χ i (c-b i) t ≠ 0 := by
    rw [h.value i c t (a i + c).toNat (by unfold c; omega),
        h.value i (c-b i) t (a i + (c-b i)).toNat (by unfold c; omega)]
    exact sub_ne_zero.mpr ht
  let r := (h.χ i c t - h.χ i (c-b i) t)⁻¹ •
    (T i c t - h.χ i (c-b i) t • (1 : S))
  refine ⟨r,(toralPart D).smul_mem (sub_mem (toralBinomial_mem D i c t)
    ((toralPart D).smul_mem (one_mem _) _)) _, ?_, fun u hu => ?_⟩
  · unfold r
    rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, map_one, Module.End.one_apply, h.binomial, ← sub_smul,
      inv_smul_smul₀ ne]
  · obtain ⟨z,hz⟩ := h.diagonal hy hu
    refine ⟨0, ?_⟩
    unfold r
    rw [hz, map_smul, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
      map_smul, LinearMap.smul_apply, map_one, Module.End.one_apply, hy.2,
      sub_self, smul_zero, smul_zero, zero_smul]

variable [Fintype ι] (hc : D.toCartanDatum.IsFiniteType)
local notation "C" => D.toCartanDatum

include hc h in
private theorem negative {r : S} (hr : r ∈ rootPart D .neg) : P (R r x) := by
  classical
  let G (s : S) := ∀ (m : ι → ℤ), 0 ≤ m → ∀ y : X.V, h.shift ((C).toWeight m) y →
    (m = 0 → y = x) → P (R s y)
  suffices H : G r from H 0 le_rfl x (by rw [CartanDatum.toWeight_zero]; exact h.top) (fun _ => rfl)
  have one : G 1 := by
    intro m hm y hy he
    rw [map_one, Module.End.one_apply]
    by_cases e : m = 0
    · rw [he e]
      exact ⟨1,one_mem _,by simp,fun u hu => by simpa using h.diagonal h.top hu⟩
    exact h.collapse_shift hy (fun z => e (hc.toWeight_injective (z.trans (C).toWeight_zero.symm)))
  suffices H : ∀ s, G s → G (s*r) by simpa using H 1 one
  induction hr using Algebra.adjoin_induction with
  | mem t ht =>
    obtain ⟨j,n,rfl⟩ := ht
    intro s hs m hm y hy he
    rw [map_mul, Module.End.mul_apply]
    let m' : ι → ℤ := m + (n : ℤ) • Pi.single j 1
    have disp (i : ι) : (C).toWeight m' i = (C).toWeight m i - displacement D .neg j n i := by
      unfold m'
      rw [CartanDatum.toWeight_add, CartanDatum.toWeight_smul, CartanDatum.toWeight_single]
      simp [
        CartanDatum.simpleRoot, displacement, sub_eq_add_neg]
    apply hs m'
    · intro i
      simp only [m', Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split <;> simp [add_nonneg (hm i) (Int.natCast_nonneg n)]
      exact hm i
    · constructor
      · intro i
        rw [disp, ← Module.End.mul_apply, ← map_mul, torus_dp, map_smul, LinearMap.smul_apply,
          map_mul, Module.End.mul_apply, hy.1, map_smul, smul_smul, ← weight_add]
        congr 2
        omega
      · intro i c t
        rw [disp, ← Module.End.mul_apply, ← map_mul, toralBinomial_mul_dp, map_mul,
          Module.End.mul_apply, hy.2, map_smul, show c + displacement D .neg j n i -
            (C).toWeight m i = c - ((C).toWeight m i - displacement D .neg j n i) by omega]
    · intro e
      have ej := congrFun e j
      simp [m'] at ej
      have z : n = 0 := by have hj := hm j; change 0 ≤ m j at hj; omega
      simp [m',z] at e
      simp [z,he e]
  | algebraMap c =>
    intro s hs m hm y hy he
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, LinearMap.smul_apply]
    exact smul_closed (hs m hm y hy he) _
  | add u v _ _ hu hv =>
    intro s hs m hm y hy he
    rw [mul_add, map_add, LinearMap.add_apply]
    exact sum_closed (hu _ hs _ hm y hy he) (hv _ hs _ hm y hy he)
  | mul u v _ _ hu hv =>
    intro s hs
    rw [← mul_assoc]
    exact hv _ (hu _ hs)

omit [Fintype ι] in
theorem _root_.CatLib.QuantumGroup.Lusztig.Highest.negative_of_toral
    (hx : Highest D X a x) (htor : ∀ t ∈ toralPart D, ∃ c : k, R t x = c • x) (r : S) :
    ∃ f ∈ rootPart D .neg, R f x = R r x := by
  have hr : r ∈ triangularSpan D := by rw [triangularSpan_eq_top]; trivial
  induction hr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f,hf,t,ht,e,he,rfl⟩ := hy
    obtain ⟨c,hc'⟩ : ∃ c : k, R e x = c • x := by
      induction he using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨i,n,rfl⟩ := hu
        cases n
        · exact ⟨1,by simp⟩
        · exact ⟨0,by rw [hx.killed i _ (Nat.succ_pos _), zero_smul]⟩
      | algebraMap r => exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨z,hz⟩ := ha
        obtain ⟨w,hw⟩ := hb
        exact ⟨z+w, by rw [map_add, LinearMap.add_apply, hz, hw, add_smul]⟩
      | mul _ _ _ _ ha hb =>
        obtain ⟨z,hz⟩ := ha
        obtain ⟨w,hw⟩ := hb
        exact ⟨w*z, by rw [map_mul, Module.End.mul_apply, hw, map_smul, hz, smul_smul]⟩
    obtain ⟨d,ed⟩ := htor _ ht
    refine ⟨_, (rootPart D .neg).smul_mem hf (c*d), ?_⟩
    rw [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, hc', map_smul, map_mul, Module.End.mul_apply,
      ed, map_smul, mul_smul]
  | zero => exact ⟨0,zero_mem _,rfl⟩
  | add _ _ _ _ hy hz =>
    obtain ⟨f,hf,ef⟩ := hy
    obtain ⟨g,hg,eg⟩ := hz
    exact ⟨_, add_mem hf hg, by rw [map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, ef,eg]⟩
  | smul c _ _ hy =>
    obtain ⟨f,hf,ef⟩ := hy
    exact ⟨_, (rootPart D .neg).smul_mem hf c,
      by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ef]⟩

include h in
omit [Fintype ι] in
theorem toral_scalar (t : S) (ht : t ∈ toralPart D) : ∃ c : k, R t x = c • x :=
  h.diagonal h.top ht

include hc h in
theorem project_orbit (r : S) :
    ∃ u : S, R u x = x ∧ ∃ z : k, R u (R r x) = z • x := by
  suffices v : P (R r x) by
    obtain ⟨u,_,eu,hu⟩ := v
    exact ⟨u,eu,by simpa using hu 1 (one_mem _)⟩
  obtain ⟨f,hf,ef⟩ := h.toHighest.negative_of_toral h.toral_scalar r
  rw [← ef]
  exact h.negative hc hf

end TopCharacter
end CatLib.QuantumGroup.Lusztig
