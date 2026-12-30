/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:18:38 +08:00
-/
import integrations.gln.RankinBounds
import AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part05

/-! # A bound at one good place controls the L-function zeros

Adapted from the constant-twist argument in
AnabelianGeometry/Foundations/GaloisRepresentations/Weights/Part05.lean
of constantterm/gln (Apache 2.0, see LICENSES/gln). We allow mixed
weights. After decomposing into constant twists, use one place to
bound each twist. The poles may have different weights.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.B2 CommonElement LocalFactorRoots
open ProductFormulaTraceTheory Polynomial

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {ℓ d : ℕ} [Fact ℓ.Prime]
local notation "L" => PadicAlgCl ℓ

theorem CurveTheorems.mixed_bounds (th : CurveTheorems)
    (hK : B.IsFunField ka K) (hl : (ℓ : ka) ≠ 0)
    (σ : Gal K ℓ d) (S : Finset (P ka K)) (A : Sat ka K L) (io : L →+* ℂ)
    (hs : S.Nonempty) (realized : ∀ v ∉ S, σ.HasFrobeniusRootsAt v (A v))
    {R : ℝ} (hR : 0 ≤ R) (v : P ka K) (hv : v ∉ S)
    (bound : ∀ z ∈ A v, ‖io z‖ ≤ R ^ v.deg) :
    ∃ Z P : Multiset L, A.IsPartialLFunction₄ (sS S) Z P ∧
      (∀ z ∈ Z, ‖io z‖ ^ 2 ≤ Nat.card ka * R^2) ∧ 0 ∉ P := by
  obtain ⟨p,f,hB,hr⟩ := exists_bs_and_card_eq_pow hK hl
  obtain ⟨sq,hq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : L) (show 0 < 2 by decide)
  have ram : (σ.Ram ka).Finite := by
    apply (S.finite_toSet.image Subtype.val).subset
    rintro _ ⟨x,rfl,n⟩
    exact ⟨x,not_not.mp (fun hx => n (realized x hx).1),rfl⟩
  obtain ⟨N,r,τ,a,data,parts⟩ := (th.tensor ka K ℓ sq d hK hl hq σ).2.2 ram
  have nz (i : Fin N) : a i ≠ 0 := fun h => by simpa [h] using (data i).2.1
  choose T _ ht using fun i => (th.langlands ka K ℓ sq (r i) hK hl hq).2.1 (τ i) (data i).1
  have at_place (i) (w : P ka K) (hw : w ∉ S) :=
    ht i w ((data i).2.2 w (realized w hw).1)
  have pure (i) : IsPureOffSet (τ i) S (T i) io := by
    refine ⟨hs,fun w hw => ⟨at_place i w hw,fun x hx => ?_⟩⟩
    obtain ⟨_,_,e⟩ := ((th.langlands ka K ℓ sq (r i) hK hl hq).2.2.2.2 _ (data i).1).2.1
    exact ((e w _ (at_place i w hw)).2 x hx).1 io
  have split (w : P ka K) (hw : w ∉ S) :
      A w = ∑ i, (T i w).map (a i ^ w.deg * ·) := by
    obtain ⟨s,h,g⟩ := CongruenceComparison.fx hB w
    rw [← (realized w hw).2 s h _ g,parts _ _ (actsAsPowerOnRootsOfUnity_of_frobAt hK w h g),
      roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => (Matrix.charpoly_monic _).ne_zero)]
    simp only [roots_charpoly_smul_eq_map _ (pow_ne_zero _ (nz _)),
      fun i => (at_place i w hw).2 s h _ g]
    rfl
  have small (i : Fin N) : ‖io (a i)‖ ≤ R := by
    obtain ⟨x,hx⟩ : ∃ x, x ∈ T i v := Multiset.card_pos_iff_exists_mem.mp
      (by
        rw [(iv_and_eq_charpoly_roots_of_rt hB (at_place i v hv)).2,
          IsAlgClosed.card_roots_eq_natDegree,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
        exact (data i).1.1)
    have m : a i ^ v.deg * x ∈ A v := by
      rw [split v hv]
      exact Multiset.mem_sum.mpr ⟨i,Finset.mem_univ _,Multiset.mem_map_of_mem _ hx⟩
    have le := bound _ m
    rw [map_mul,norm_mul,((pure i).2 v hv).2 x hx,mul_one,map_pow,norm_pow] at le
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt (KroneckerEigenvalues.d1 hB v)) hR le
  choose Z P rep z pole using fun i => (th.weight ka K ℓ sq (r i) hK hl hq
    (τ i) S (T i) io (pure i)).1
  have no_zero {X : Fin N → Multiset L} (h : ∀ i, 0 ∉ X i) : 0 ∉ ∑ i, (X i).map (a i * ·) := by
    intro m
    obtain ⟨i,_,m⟩ := Multiset.mem_sum.mp m
    obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp m
    exact h i ((mul_eq_zero.mp e).resolve_left (nz i) ▸ hy)
  refine ⟨∑ i, (Z i).map (a i * ·),∑ i, (P i).map (a i * ·),
    ⟨no_zero (fun i => (rep i).1),fun n hn => ?_⟩,?_,no_zero ?_⟩
  · have F := finite_places_deg_dvd₃ hB hr hn
    rw [psm_sum_map_mul,psm_sum_map_mul,← Finset.sum_sub_distrib]
    simp only [← mul_sub,← fun i => (rep i).2 n hn,snf F,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx,good⟩ := (@Finset.mem_filter _ _ (_) _ _).mp hx
    rw [split x (mt mS.mpr good),psm_sum_map_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul,Nat.mul_div_cancel' (F.mem_toFinset.mp hx),mul_left_comm]
  · intro x hx
    obtain ⟨i,_,m⟩ := Multiset.mem_sum.mp hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp m
    rw [map_mul,norm_mul,mul_pow,mul_comm]
    exact mul_le_mul (z i y hy) (pow_le_pow_left₀ (norm_nonneg _) (small i) _)
      (sq_nonneg _) (Nat.cast_nonneg _)
  · intro i m
    have e := pole i 0 m
    rw [map_zero,norm_zero] at e
    exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') e.symm

end CatLib.Frobenius.Gln
