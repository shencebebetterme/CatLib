/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:14:02 +08:00
-/
import integrations.gln.CurveZeta
import integrations.gln.BlockFields
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main02

/-! # Splitting off the contribution of the geometric invariants

The point count for these invariants is the trace of a single power of
the constant Frobenius times the number of points. A single good place
suffices to compute the modulus of all its eigenvalues.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open Module

namespace AffineCurve

variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ A V} {i : M →* A} {C : AffineCurve i p}

theorem finite_points (C : AffineCurve i p) (hp : ℓ ≠ p) (m : ℕ) (hm : 0 < m) :
    {o : PlaceOrbitQuotient (⊤ : Subgroup (GK C.K)) |
      IsPlaceOff C.Z o.out ∧ dg p ⊤ o.out ∣ m}.Finite := by
  have h := (fundamentalIdentity_holds ℓ p C.k C.K
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩ ⊤ isOpen_univ).1
  exact ((Set.finite_le_nat m).biUnion fun n _ => h n).subset fun o ho =>
    Set.mem_biUnion (Nat.le_of_dvd hm ho.2) ⟨ho.1.1,rfl⟩

namespace Constants

variable (F : C.Constants) [T2Space A] [IsTopologicalGroup A] [CompactSpace M]
  (N : NormalInclusion i) {S : Submodule ℂ V}
  (b : IsCompl (pull ρ i).invariants S)

variable (ρ) in
omit [FiniteDimensional ℂ V] in
theorem invariant_power {s : ClosureValuationSubring C.K} {g : GK C.K}
    {n d : ℕ} (hg : Fr p g s d) (hd : d ∣ F.r*n) :
    (N.coefficients ρ).h0 (C.map (g ^ (F.r*n/d))) = C.h0 N ρ F ^ n := by
  have : CharP C.K p := charP_of_injective_algebraMap (algebraMap C.k C.K).injective p
  have : CharP (Cl C.K) p := charP_of_injective_algebraMap (algebraMap C.K (Cl C.K)).injective p
  have h (k : ℕ) (x : Cl C.K) (hx : x ∈ kSet (K := C.K) p) :
      (g ^ k) x = x ^ p ^ (d*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_pow,HE.frobenius_eq_pow_on_kSet p hg hx,
        ← pow_mul,← pow_add,mul_add,mul_one,add_comm d]
  obtain ⟨y,e⟩ := F.diff (g ^ (F.r*n/d)) n
    (fun x hx => by simpa only [Nat.mul_div_cancel' hd] using h (F.r*n/d) x hx)
  rw [e,map_mul,map_pow,N.h0_trivial,mul_one]
  rfl

theorem invariant_pure (hp : ℓ ≠ p) (pure : C.Pure ρ) :
    ∀ z ∈ (C.h0 N ρ F).charpoly.roots, ‖z‖ = 1 := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  obtain ⟨v,hv⟩ := C.good_place
  obtain ⟨s,hs⟩ := RankOneTwistsMain.up1 v.val
  have m : IsPlaceOff C.Z s :=
    ⟨RankOneTwistsMain.nt (hs ▸ v.2.2),by rw [hs]; exact mt (C.mem_cut v).mpr hv⟩
  obtain ⟨_,eq⟩ := p0 ℓ p C.k C.K hB F.r F.size
  obtain ⟨_,hd,hg⟩ := (eq v).2 s hs
  have k := (lo (H := ⊤) hB isOpen_univ m.1).2
  rw [hd] at k
  have h := pure s m _ ((hg _).mpr k)
  obtain ⟨S,b⟩ := Submodule.exists_isCompl (pull ρ i).invariants
  have e : (N.coefficients ρ).h0 (C.map (fr p ⊤ s)) = C.h0 N ρ F ^ v.deg := by
    simpa only [Nat.div_self k.1,pow_one] using
      F.invariant_power ρ N (n := v.deg) k (dvd_refl _)
  change PureAt (N.coefficients ρ).h0 (C.map F.lift)
  apply PureAt.of_pow (d1 hB v)
  unfold PureAt
  rw [map_pow,← show (N.coefficients ρ).h0 (C.map (fr p ⊤ s)) =
    (N.coefficients ρ).h0 (C.map F.lift) ^ v.deg from e]
  exact (h.split (N.character b)).1

theorem split_sum (hp : ℓ ≠ p) (n : ℕ) (hn : 1 ≤ n) :
    F.total (fun g => character ρ g⁻¹) n =
      F.total (fun _ => 1) n * LinearMap.trace ℂ _ (C.h0 N ρ F ^ n) +
        F.total (fun g => character (N.quotient b) g⁻¹) n := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  have fin := C.finite_points hp (F.r*n) (Nat.mul_pos F.pos hn)
  have sums (f : A → ℂ) : C.pointSum f (F.r*n) =
      ∑ o ∈ fin.toFinset, (dg p ⊤ o.out : ℂ) *
        f (C.map ((fr p ⊤ o.out)⁻¹ ^ (F.r*n / dg p ⊤ o.out))) :=
    finsum_mem_eq_finite_toFinset_sum _ fin
  unfold total
  rw [sums,sums,sums,div_mul_eq_mul_div,← add_div,Finset.sum_mul,← Finset.sum_add_distrib]
  refine congrArg (· / (F.r : ℂ)) (Finset.sum_congr rfl fun o ho => ?_)
  obtain ⟨hs,hd⟩ := fin.mem_toFinset.mp ho
  have hg := (lo (H := ⊤) hB isOpen_univ hs.1).2
  rw [N.character b]
  have e : character (N.coefficients ρ).h0
      (C.map ((fr p ⊤ o.out)⁻¹ ^ (F.r*n/dg p ⊤ o.out)))⁻¹ =
      LinearMap.trace ℂ _ (C.h0 N ρ F ^ n) := by
    rw [← map_inv,inv_pow,inv_inv,character,F.invariant_power ρ N hg hd]
  rw [e,mul_add,mul_one]

end Constants
end AffineCurve
end CatLib.Frobenius.Gln
