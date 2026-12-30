/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:40:59 +08:00
-/
import integrations.gln.OpenCompanions
import CatLib.FusionCategory.Frobenius.FiniteConjugacy

/-! # Replacing finite-quotient tests by point interpolation

It suffices to interpolate one point in each of finitely many distinct
degrees. The cost may be linear in the sum of the degrees. No condition
on the image of the curve in a prescribed finite quotient is imposed.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Filter
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A U : Type} [Group A] [TopologicalSpace A] [Group U] {j : A →* U}
  {X : FrobeniusPoints A} {p ℓ q t : ℕ} [Fact p.Prime]

def Interpolation (X : FrobeniusPoints A) (p ℓ : ℕ) [Fact p.Prime] (j : A →* U) : Prop :=
  ∃ q C : ℕ, 1 < q ∧ ¬ ℓ ∣ q ∧ ∀ (S : Finset ℕ) (w : ℕ → A),
    S.Nonempty → (∀ n ∈ S, 0 < n ∧ w n ∈ X.points n) →
    ∃ L : Slice X p q (C * ∑ i ∈ S, i), (∀ n ∈ S, L.Through n (w n)) ∧
      L.Unramified ∧ FiniteTame L.omitPlaces (j.comp L.map)

namespace Slice

def weaken (L : Slice X p q t) {b : ℕ} (h : t ≤ b) : Slice X p q b :=
  { L with complexity := fun g hg => (L.complexity g hg).trans (Int.ofNat_le.mpr h) }

theorem Through.conjugate {L : Slice X p q t} {n : ℕ} {a : A} (h : L.Through n a) :
    ∃ g, IsConj (L.map g) a := by
  obtain ⟨v,g,_,e⟩ := h
  exact ⟨g^(n / v.v.deg),by rwa [map_pow]⟩

end Slice

variable [IsTopologicalGroup A] [CompactSpace A]

theorem Interpolation.finite (h : Interpolation X p ℓ j) (listed : Listed X)
    (dense : Dense X.forward) : FiniteSlicing X p ℓ j := by
  obtain ⟨L,e⟩ := listed
  rw [← e] at h dense ⊢
  obtain ⟨q,C,le,away,interp⟩ := h
  refine ⟨q,le,away,fun N b hb x hx => ?_⟩
  obtain ⟨S,w,bm,eq,mem,cover⟩ := PointClasses.force_quotient (L := L) dense N hb hx
  let k := ∑ i ∈ S, i
  refine ⟨C * 3,?_⟩
  filter_upwards [eventually_ge_atTop (k+b+1)] with m hm
  intro a ha
  have lt (i) (hi : i ∈ S) : i < m+b := by
    have u : i ≤ k := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi
    omega
  have ne : m+b ∉ S := fun s => (lt _ s).ne rfl
  let z := Function.update w (m+b) a
  have old (i) (hi : i ∈ S) : z i = w i := Function.update_of_ne (lt i hi).ne _ _
  have new : z (m+b) = a := Function.update_self _ _ _
  obtain ⟨R,u,v,g⟩ := interp (insert (m+b) S) z (Finset.insert_nonempty _ _) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [new]
      exact ⟨by omega,ha⟩
    rw [old i hi]
    exact mem i hi)
  have bound : C * (∑ i ∈ insert (m+b) S, i) ≤ C * 3 * m := by
    rw [Finset.sum_insert ne,mul_assoc]
    exact Nat.mul_le_mul_left _ (show m+b+k ≤ 3*m by omega)
  have good (i) (hi : i ∈ S) : R.Through i (w i) :=
    (old i hi) ▸ u i (Finset.mem_insert_of_mem hi)
  refine ⟨R.weaken bound,eq ▸ good b bm,new ▸ u _ (Finset.mem_insert_self _ _),v,?_,g⟩
  exact cover R.map fun i hi => (good i hi).conjugate

open Lean in
run_cmd do
  for name in [``one_coset, ``onto_of_classes, ``PointClasses.force_quotient,
      ``Interpolation.finite] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
