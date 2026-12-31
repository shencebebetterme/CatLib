/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:50:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurveEvaluations
public import CatLib.FusionCategory.Frobenius.SeparableReduction

/-! # Generic evaluations preserve field operations and separability -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

open MvPolynomial IntermediateField Filter

variable {b : MvPolynomial J k} {f : PartialMap K E} {G : Filter (PartialMap K E)}

def Generic (G : Filter (PartialMap K E)) : Prop := ∀ a : K, ∀ᶠ f in G, a ∈ f.dom

theorem generic_family {P : PartialMap K E → Prop}
    (h : ∀ H : Finset K, ∃ f, P f ∧ ∀ a ∈ H, a ∈ f.dom) :
    ∃ G : Filter (PartialMap K E), G.NeBot ∧ Generic G ∧ ∀ᶠ f in G, P f := by
  choose a p m using h
  refine ⟨Filter.map a atTop,inferInstance,fun x => ?_,eventually_map.mpr (Eventually.of_forall p)⟩
  exact eventually_map.mpr ((eventually_ge_atTop ({x} : Finset K)).mono fun H le =>
    m H x (le (Finset.mem_singleton_self x)))

namespace Generic

variable (g : Generic G)
include g

theorem many {H : Set K} (fin : H.Finite) : ∀ᶠ f in G, ∀ a ∈ H, a ∈ f.dom :=
  fin.eventually_all.mpr fun _ _ => g _

theorem nz {u : K} (h : u ≠ 0) : ∀ᶠ f in G, f.val u ≠ 0 := by
  filter_upwards [g u,g u⁻¹] with f m n
  intro e
  have a := f.mul m n
  rw [mul_inv_cancel₀ h,f.one,e,zero_mul] at a
  exact one_ne_zero a

theorem adjoin_mem {H : Set K} (U : PartialMap K E → Subfield E)
    (base : ∀ a : k, ∀ᶠ f in G, f.val (algebraMap k K a) ∈ U f)
    (gen : ∀ a ∈ H, ∀ᶠ f in G, f.val a ∈ U f)
    {y : K} (m : y ∈ adjoin k H) : ∀ᶠ f in G, f.val y ∈ U f := by
  induction m using IntermediateField.adjoin_induction with
  | mem _ w => exact gen _ w
  | algebraMap c => exact base c
  | add x y _ _ a b =>
    filter_upwards [a,b,g x,g y] with f u v m n
    rw [f.add m n]
    exact add_mem u v
  | mul x y _ _ a b =>
    filter_upwards [a,b,g x,g y] with f u v m n
    rw [f.mul m n]
    exact mul_mem u v
  | inv x _ a =>
    filter_upwards [a,g x,g x⁻¹] with f u m n
    rw [f.inv m n]
    exact (U f).inv_mem u

variable {F : Type} [Field F] [Algebra F E] [Algebra.IsAlgebraic F E]

omit g in
theorem sep_of_power [Fact p.Prime] [CharP F p] {w : E}
    (h : w ∈ adjoin F {w ^ p}) : IsSeparable F w := by
  have sub : w ∈ (adjoin F {w^p}).toSubalgebra := h
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (show IsAlgebraic F (w ^ p) from Algebra.IsAlgebraic.isAlgebraic _),
    Algebra.adjoin_singleton_eq_range_aeval] at sub
  obtain ⟨P,e⟩ := sub
  refine Affine.Jets.power_separable p 0 (RingHom.id F) P
    (x := w) (b := 1) (Subring.one_mem _) one_ne_zero ?_
  rw [pow_one,one_mul,RingHom.comp_id]
  exact e

theorem separable (p : ℕ) [Fact p.Prime] [CharP F p] [CharP k p]
    (base : ∀ a : k, ∀ᶠ f in G, f.val (algebraMap k K a) ∈ (algebraMap F E).fieldRange)
    {x : K} (sep : IsSeparable k x) : ∀ᶠ f in G, IsSeparable F (f.val x) := by
  obtain ⟨P,e⟩ := Affine.Jets.recover (p := p) x sep 1
  rw [pow_one] at e
  have m : x ∈ adjoin k {x^p} := by
    have h : x ∈ Algebra.adjoin k ({x^p} : Set K) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨P,e⟩
    exact algebra_adjoin_le_adjoin _ _ h
  let U (f : PartialMap K E) := adjoin F {f.val x ^ p}
  have sub (f) : (algebraMap F E).fieldRange ≤ (U f).toSubfield := by
    rintro _ ⟨a,rfl⟩
    exact (U f).algebraMap_mem _
  refine (g.adjoin_mem (fun f => (U f).toSubfield)
    (fun a => (base a).mono fun f h => sub f h) ?_ m).mono (fun _ h => sep_of_power (p := p) h)
  rintro _ (rfl : _ = _)
  filter_upwards [g x] with f h
  rw [f.pow h]
  exact mem_adjoin_simple_self _ _

end Generic

end Axis

end CatLib.Frobenius.External.Companion.Specialization
