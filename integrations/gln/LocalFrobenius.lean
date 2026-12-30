/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:57:16 +08:00
-/
import AnabelianGeometry.Foundations.LocalFields.PadicComplex.Main
import AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.OnRootsOfUnity
import AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.ResidueTorsion
import integrations.gln.CyclotomicAction
import CatLib.FusionCategory.Frobenius.CompletedPlace

/-! # A Teichmüller pair at a fixed place

Choose an isometric Frobenius lift on the completed algebraic closure
of the local field. The residue calculation uses the Teichmüller
representatives of gln, as in Foundations/LocalFields/FrobeniusLift/Reduction.lean
of constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open External.Companion PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.G.SectionDatumSenTheory (G0_holds)
open PadicSections.G.ArtinSchreierPicard
open FrobeniusLiftReduction
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

theorem isometric_frobenius (ι : ℂ ≃+* ℂ_[p]) :
    ∃ τ : ℂ ≃+* ℂ, (∀ x, ‖ι (τ x)‖ = ‖ι x‖) ∧
      (∀ x, ‖ι x‖ ≤ 1 → ‖ι (τ x - x^p)‖ < 1) ∧
      ∀ N, 0 < N → ¬p ∣ N → ∀ z : ℂ, z^N = 1 → τ z = z^p := by
  obtain ⟨Φ,h,hΦ⟩ := OnRootsOfUnity.exists_frobenius_lift_on_rootsOfUnity (l := p) G0_holds
  let τ := (ι.trans Φ).trans ι.symm
  have e (x) : ι (τ x) = Φ (ι x) := ι.apply_symm_apply _
  refine ⟨τ,fun x => by rw [e]; exact h _,fun x hx => ?_,fun N hn d z hz => ?_⟩
  · obtain ⟨ζ,hζ,k⟩ := teich ResidueTorsion.rs _ hx
    have eq : Φ ζ = ζ^p := by
      rcases hζ with rfl | ⟨n,hn,d,h₁⟩
      · rw [map_zero,zero_pow (Fact.out : p.Prime).ne_zero]
      exact hΦ _ _ hn d h₁
    have b : ‖ζ‖ ≤ 1 := by
      rcases hζ with rfl | ⟨n,hn,_,h₁⟩
      · simp
      exact (norm_root hn h₁).le
    rw [map_sub,e,map_pow,show Φ (ι x) - ι x ^ p = Φ (ι x - ζ) + (ζ^p - ι x ^ p) by
      rw [map_sub,eq]; ring]
    exact lt_add (by rw [h]; exact k) (pw b hx (by rwa [norm_sub_rev]) _)
  apply ι.injective
  rw [e,map_pow]
  exact hΦ _ N hn d (by rw [← map_pow,hz,map_one])

/-- Compatibility both on the residue field and on the tripod. -/
def AtPlace (ι : ℂ ≃+* ℂ_[p]) (m : ProfiniteInt₃) (f : F2) : Prop :=
  ∃ τ : ℂ ≃+* ℂ, (∀ x, ‖ι (τ x)‖ = ‖ι x‖) ∧
    (∀ x, ‖ι x‖ ≤ 1 → ‖ι (τ x - x^p)‖ < 1) ∧ Chi τ m ∧ OfTower τ m f

theorem local_pair (ι : ℂ ≃+* ℂ_[p]) :
    ∃ m f, Exponent m p ∧ IsGrothendieckTeichmullerPair m f ∧ AtPlace ι m f := by
  obtain ⟨τ,a,b,h⟩ := isometric_frobenius ι
  obtain ⟨m,f,c,pair,tower⟩ := pair_of_tower τ
  exact ⟨m,f,fun N n d => c N p n
    (h N n d _ (isPrimitiveRoot_circleExp_one_div n).pow_eq_one),pair,τ,a,b,c,tower⟩

end CatLib.Frobenius.Gln.Braids
