/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:59:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedUltrapower
public import CatLib.FusionCategory.Frobenius.ClosedResidue
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-! # Bounded elements of a field ultrapower

The bounded elements form a valuation ring. Their sizes have unique
finite ultralimits by compactness of bounded closed intervals. The ring
itself only needs the ordinary triangle inequality.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open Filter ValuedDescent
open scoped Classical NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {ι K : Type*} [Field K] (U : Ultrafilter ι) (w : AbsoluteValue K ℝ≥0)

def Bounded (x : Ultra U K) : Prop :=
  ∃ f : ι → K, quotient U f = x ∧ ∃ C, ∀ᶠ i in U, w (f i) ≤ C

theorem bounded_iff (f : ι → K) :
    Bounded U w (quotient U f) ↔ ∃ C, ∀ᶠ i in U, w (f i) ≤ C := by
  refine ⟨?_, fun h => ⟨f, rfl, h⟩⟩
  rintro ⟨g, he, C, hc⟩
  exact ⟨C, (((quotient_eq _).mp he).and hc).mono fun i hi => hi.1 ▸ hi.2⟩

theorem bounded_base (a : K) : Bounded U w (base U a) :=
  ⟨fun _ => a, rfl, w a, Eventually.of_forall fun _ => le_rfl⟩

theorem abs_neg (x : K) : w (-x) = w x := by
  apply (sq_eq_sq₀ zero_le zero_le).mp
  rw [← map_pow, ← map_pow, neg_sq]

def boundedRing : ValuationSubring (Ultra U K) where
  carrier := {x | Bounded U w x}
  zero_mem' := by simpa using bounded_base U w 0
  one_mem' := by simpa using bounded_base U w 1
  add_mem' := by
    rintro _ _ ⟨f, rfl, C, hc⟩ ⟨g, rfl, D, hd⟩
    exact ⟨f+g, map_add _ _ _, C+D, (hc.and hd).mono fun i hi =>
      (w.add_le _ _).trans (add_le_add hi.1 hi.2)⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl, C, hc⟩ ⟨g, rfl, D, hd⟩
    refine ⟨f*g, map_mul _ _ _, C*D, (hc.and hd).mono fun i hi => ?_⟩
    rw [Pi.mul_apply, map_mul]
    exact mul_le_mul' hi.1 hi.2
  neg_mem' := by
    rintro _ ⟨f, rfl, C, hc⟩
    refine ⟨-f, map_neg _ _, C, ?_⟩
    simpa only [Pi.neg_apply, abs_neg] using hc
  mem_or_inv_mem' := by
    intro x
    obtain ⟨f, rfl⟩ := surj U x
    have h : ∀ᶠ i in U, w (f i) ≤ 1 ∨ w (f i)⁻¹ ≤ 1 :=
      Eventually.of_forall fun i => by
        rw [map_inv₀]
        exact (le_total (w (f i)) 1).imp_right inv_le_one_of_one_le₀
    rcases Ultrafilter.eventually_or.mp h with h | h
    · exact Or.inl ⟨f, rfl, 1, h⟩
    · exact Or.inr ⟨fun i => (f i)⁻¹, rfl, 1, h⟩

abbrev B := ↥(boundedRing U w)
abbrev FieldLimit := IsLocalRing.ResidueField (B U w)

theorem closed [IsAlgClosed K] : IsAlgClosed (FieldLimit U w) := by
  let : IsAlgClosed (Ultra U K) := ValuedDescent.closed U
  exact closed_residue (boundedRing U w)

def const : K →+* B U w := (base U).codRestrict (boundedRing U w).toSubring (bounded_base U w)

def incl : K →+* FieldLimit U w := (IsLocalRing.residue _).comp (const U w)

theorem exists_size (x : B U w) :
    ∃ a : ℝ≥0, ∀ f : ι → K, quotient U f = x.val → Tendsto (w ∘ f) U (𝓝 a) := by
  obtain ⟨f, hf, C, hc⟩ := (show Bounded U w x.val from x.property)
  have hm : Set.Icc 0 C ∈ U.map (w ∘ f) :=
    hc.mono fun _ hi => ⟨zero_le, hi⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have ht : Tendsto (w ∘ f) U (𝓝 a) := ha
  exact ⟨a, fun g hg => ht.congr'
    (((quotient_eq U).mp (hf.trans hg.symm)).mono fun i hi => congrArg w hi)⟩

def size (x : B U w) := (exists_size U w x).choose

theorem tendsto_size (x : B U w) {f : ι → K} (hf : quotient U f = x.val) :
    Tendsto (w ∘ f) U (𝓝 (size U w x)) := (exists_size U w x).choose_spec _ hf

theorem size_const (a : K) : size U w (const U w a) = w a :=
  tendsto_nhds_unique (tendsto_size U w _ (f := fun _ => a) rfl) tendsto_const_nhds

theorem size_mul (x y : B U w) : size U w (x*y) = size U w x * size U w y := by
  obtain ⟨f,hf⟩ := surj U x.val
  obtain ⟨g,hg⟩ := surj U y.val
  have he : quotient U (f*g) = (x*y).val := by rw [map_mul, hf, hg]; rfl
  exact tendsto_nhds_unique (tendsto_size U w _ he)
    (((tendsto_size U w _ hf).mul (tendsto_size U w _ hg)).congr'
      (Eventually.of_forall fun i => (map_mul w (f i) (g i)).symm))

end CatLib.Frobenius.UltraLimit
