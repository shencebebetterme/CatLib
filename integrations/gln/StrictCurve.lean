/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:16:29 +08:00
-/
import integrations.gln.PointCurves
import CatLib.FusionCategory.Frobenius.ParabolicWeights

/-! # The invariant spectrum for a system of strictly negative weights

The radius need not be uniform on the variety. Use finiteness of
the spectrum at a single point of the test curve, then apply the
mixed estimate there. This rules out cancellation at the middle
radius in the alternating trace.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module Filter Topology
set_option backward.isDefEq.respectTransparency false

private theorem strict_radius (T : Multiset ℂ) (d : ℕ)
    (h : ∀ z ∈ T, ‖z‖ < 1) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ z ∈ T, ‖z‖ ≤ s ^ d := by
  have t : Tendsto (fun s : ℝ => s ^ d) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Iio (1 : ℝ)) ((continuous_pow d).tendsto (1 : ℝ)))
  have e : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), ∀ z ∈ T, ‖z‖ ≤ s ^ d :=
    (eventually_all_finite T.finite_toSet).mpr fun z m =>
      (t.eventually (lt_mem_nhds (h z m))).mono fun _ u => le_of_lt u
  have l : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
  have u : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), 0 < s :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
  exact (u.and (l.and e)).exists

namespace AffineCurve

variable {A M V W : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {i : M →* A} {C : AffineCurve i p}

def Small (C : AffineCurve i p) (ρ : Representation ℂ A V) : Prop :=
  ∀ s, IsPlaceOff C.Z s → ∀ g, FrobAt g s → ∀ z ∈ (ρ (C.map g)).charpoly.roots, ‖z‖ < 1

theorem Small.bound (h : C.Small ρ) (hp : ℓ ≠ p) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ C.Bounded ρ r := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  obtain ⟨v,hv⟩ := C.good_place
  obtain ⟨s,hs,hg⟩ := CongruenceComparison.fx hB v
  have o : IsPlaceOff C.Z s := by
    rw [C.mem_cut] at hv
    exact ⟨fun e => v.property.2 (by rw [← hs,e]; rfl),hs.symm ▸ hv⟩
  obtain ⟨r,hr,e,u⟩ := strict_radius _ v.deg (h s o _ hg)
  exact ⟨r,hr,e,v,hv,s,hs,_,hg,u⟩


variable [CompactSpace A] [T2Space A] [IsTopologicalGroup A] [CompactSpace M] [T2Space M]
    (N : NormalInclusion i) (F : C.Constants)

theorem Small.strict (h : C.Small ρ) (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))] :
    ∀ z ∈ (C.h1 N c F).charpoly.roots, ¬ middleRadius (Nat.card C.k) ≤ ‖z‖ := by
  obtain ⟨r,hr,e,b⟩ := h.bound hp
  intro z m l
  have k := F.weight_bound N hp c (compact_coefficients c) hr.le b z m
  have u := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (middleRadius_pos Nat.card_pos).le l 2) (Nat.cast_nonneg _)).trans k
  rw [middleRadius_sq Nat.card_pos] at u
  exact u.not_gt (by nlinarith)

theorem strict_comparison (hp : ℓ ≠ p) (ht : t ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : C.Small ρ) (b : C.Small τ) (h : C.Matches ρ τ) :
    (C.h0 N ρ F).charpoly.roots.filter (fun z => middleRadius (Nat.card C.k) ≤ ‖z‖) =
      (C.h0 N τ F).charpoly.roots.filter (fun z => middleRadius (Nat.card C.k) ≤ ‖z‖) := by
  have u := compact_coefficients (κ := κ) c
  have v := compact_coefficients (κ := ι) d
  have := C.finite_first N hp c u
  have := C.finite_first N ht d v
  have e := congrArg (Multiset.filter fun z : ℂ => middleRadius (Nat.card C.k) ≤ ‖z‖)
    (C.comparison N hp ht c u d v h F)
  rw [Multiset.filter_add,Multiset.filter_add,Multiset.filter_eq_nil.mpr (a.strict N F hp c),
    Multiset.filter_eq_nil.mpr (b.strict N F ht d),add_zero,add_zero] at e
  exact e

end AffineCurve
end CatLib.Frobenius.Gln
