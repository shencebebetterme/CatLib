/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:51:02 +08:00
-/
import integrations.gln.FiniteComparison

/-! # Descent of universal cocycles through nonnormal subgroups

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), LFunctions/GroupRingDeterminant/
ContinuousCocycles.lean. Passing through a Sylow subgroup requires the
action on cosets in place of a quotient group.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands
open ProductFormulaTraceTheory UniversalCocycleFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {J : Type} [Fintype J] {I : Set Γ}
    {O : Type} [CommRing O] [Algebra O (PadicAlgCl l)]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private theorem out_smul (N : Subgroup Γ) (g : Γ) (q : Γ ⧸ N) :
    (↑(g * q.out) : Γ ⧸ N) = g • q := by
  change g • (↑q.out : Γ ⧸ N) = g • q
  simp

private def shift (N : Subgroup Γ) (g : Γ) (q : Γ ⧸ N) : N :=
  ⟨(g • q).out⁻¹ * (g * q.out), QuotientGroup.eq.mp (by rw [out_smul]; simp)⟩

theorem transfer_family {Λ : Type} [Ring Λ] [Algebra O Λ] (N : Subgroup Γ) [Fintype (Γ ⧸ N)] (ho : IsOpen (N : Set Γ)) (hI : I ⊆ N)
    (hI' : ∀ g ∈ I, ∀ h, h⁻¹ * (g * h) ∈ I) (κ : Γ →* Λ) (hκ : IsLocallyConstant κ) (κI : ∀ g ∈ I, κ g = 1) (c : O) (hc : c * Fintype.card (Γ ⧸ N) = 1)
    (ξ : J → N → Λ) (x : J → N) (h : Fam l O (fun g : N => κ g) (Subtype.val ⁻¹' I) ξ x) :
    ∃ (ξ : J ⊕ (Γ ⧸ N) → Γ → Λ) (y : _), Fam l O κ I ξ y := by
  refine ⟨Sum.elim (fun j g => c • ∑ q : Γ ⧸ N, κ (g • q).out * ξ j (shift N g q)) (fun _ g => c • (1 - κ g)),
    Sum.elim (fun j => x j) (fun q => q.out), fun d _ _ ρ => ⟨?_, fun z hz g => ?_⟩⟩
  · have hl : ∀ q : Γ ⧸ N, IsLocallyConstant fun g : Γ => (g • q).out := fun q =>
      by
        rw [IsLocallyConstant.iff_exists_open]
        intro g
        refine ⟨(fun h => (g * q.out)⁻¹ * (h * q.out)) ⁻¹' N, ho.preimage (by fun_prop),
          by simp,fun h hh => ?_⟩
        have e := QuotientGroup.eq.mpr (show (g * q.out)⁻¹ * (h * q.out) ∈ N from hh)
        rw [out_smul,out_smul] at e
        exact congrArg Quotient.out e.symm
    rintro (j | q) w
    · obtain ⟨a1, a2, a3⟩ := (h d ρ).1 j w
      simp only [Sum.elim_inl, map_smul, smul_mulVec, map_sum, map_mul, sum_mulVec, ← mulVec_mulVec]
      refine sm c ⟨continuous_finsetSum _ fun q _ => ?_, fun g hg => Finset.sum_eq_zero fun q _ => ?_, fun g k => ?_⟩
      · refine ((hl q).comp fun a => ρ (κ a)).continuous.matrix_mulVec (a1.comp (Continuous.subtype_mk ?_ _))
        exact (hl q).continuous.inv.mul (by fun_prop)
      · have := a2 (shift N g q) (by
          show _ * _ ∈ I
          have e : g • q = q := by
            rw [← out_smul]
            simpa using (QuotientGroup.eq.mpr (show q.out⁻¹ * (g * q.out) ∈ N from
              hI (hI' g hg _))).symm
          rw [e]; exact hI' g hg _)
        simp only at this
        rw [this, mulVec_zero]
      · have e : ∀ q, shift N (g * k) q = shift N g (k • q) * shift N k q := fun q => Subtype.ext (by simp [shift, mul_assoc,mul_smul])
        simp only at a3
        simp only [e, a3, mulVec_add, Finset.sum_add_distrib, mulVec_sum]
        congr 1
        · exact Fintype.sum_equiv (MulAction.toPerm k) _ _ fun q => by simp [mul_smul]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [mulVec_mulVec, mulVec_mulVec _ (ρ (κ g)), ← map_mul, ← map_mul, ← map_mul, ← map_mul]
          simp [shift, mul_assoc,mul_smul]
    · simp only [Sum.elim_inr, map_smul, smul_mulVec]
      refine sm c ⟨(hκ.comp fun a => ρ (1 - a) *ᵥ w).continuous, fun g hg => by simp [κI g hg], fun g k => ?_⟩
      simp [sub_mulVec, mulVec_sub]
  · have hr := (h d ρ).2 (fun a => z a) ⟨hz.1.comp continuous_subtype_val, fun a ha => hz.2.1 _ ha, fun a b => hz.2.2 _ _⟩
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_smul, smul_mulVec, map_sum, map_mul, sum_mulVec, ← mulVec_mulVec,
      ← Finset.smul_sum, ← smul_add]
    rw [Finset.sum_comm]
    simp only [← mulVec_sum, ← hr]
    have e : ∀ q : Γ ⧸ N, ρ (κ (g • q).out) *ᵥ z (shift N g q) = z g + ρ (κ g) *ᵥ z q.out - z (g • q).out := fun q => by
      rw [eq_sub_iff_add_eq', ← hz.2.2, ← hz.2.2]; simp [shift]
    have e2 : ∑ q : Γ ⧸ N, z (g • q).out = ∑ q : Γ ⧸ N, z q.out := Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => rfl
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, ← mulVec_sum, map_sub, map_one, sub_mulVec, one_mulVec]
    rw [sub_add_sub_cancel, add_sub_cancel_right, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul O, smul_smul, hc, one_smul]

open Lean in
run_cmd do
  let axioms ← collectAxioms ``transfer_family
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "transfer_family depends on {ax}"
  logInfo m!"transfer_family uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
