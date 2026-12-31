/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:10:20 +08:00
-/
import integrations.gln.MarkedTripod
import Lean.Util.CollectAxioms

/-! # The two marked inertia normalizers and centering in the full free group -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] scalarTower algebraic galois

variable {π : Map} {j : Qb →+* ℂ} {p : ℕ}
  {m : ProfiniteInt₃} {f r : F2} {t : RatFuncClosure₂}
  {σ : Qb ≃ₐ[ℚ] Qb} {α : RingAut RatFuncClosure₂}


/-- Test conjugacy into inertia after projecting both generators onto it.
The retraction removes conjugation and the rank-two centralizer calculation
then determines the conjugator itself. -/
theorem normalizer (a : IsGrothendieckTeichmullerPair m f) (e : r = fx ∨ r = fy)
    (d : F2) (b : d * lp r m * d⁻¹ ∈ range (zp r)) : d ∈ range (zp r) := by
  have u : ev r r r = r := by rcases e with rfl | rfl <;> simp
  have c : Commute (ev r r d) (lp r m) := by
    have t := (K.comm_ev (Commute.refl r) (Commute.refl r) d).symm
    have v := K.commute_profinitePow_right t m
    exact (v.mul_right v).mul_right t
  obtain ⟨n,en⟩ := b
  have l := congrArg (ev r r) en
  rw [K.map_profinitePow,map_mul,map_mul,map_inv,K.lp_map,u,c.mul_inv_cancel] at l
  have v := FreeProfiniteGroupLemmas.RankTwoCentralizer.conj_eq P1.p1_all m
    (FreeProfiniteGroupLemmas.RankTwoCentralizer.un P1.p1_all m f a) d r (en.symm.trans l)
  have y : Commute d r := mul_inv_eq_iff_eq_mul.mp v
  have z := ProfiniteBraidAction.artinCoxeter_centerOf P1.p1_all
    (FreeProfiniteGroupLemmas.all_of P1.p1_all)
  rcases e with rfl | rfl
  · exact z.1 d y
  exact ProfiniteBraidAction.cen_y z y

theorem marking_inertia (V : ValuationSubring RatFuncClosure₂) (π : Map) :
    mark π '' (Axis.stabilizing (Base Qb tt) V : Set Geom) = π '' Ine V := by
  ext w
  constructor
  · rintro ⟨g,u,rfl⟩
    exact ⟨_,(inertia_iff V g).mpr u,rfl⟩
  rintro ⟨a,u,rfl⟩
  obtain ⟨g,rfl⟩ := geo_onto a
  exact ⟨g,(inertia_iff V g).mp u,rfl⟩

theorem center (a : IsGrothendieckTeichmullerPair m f) (e : r = fx ∨ r = fy)
    (c : Coord tt t) (v : Gen j π t r) (b : Semi tt α σ.toRingEquiv)
    (u : ∀ s, mark π s = r → mark π (b.act s) = lp r m) :
    ∃ d : Geom, mark π d = 1 ∧ Centered Qb t (d.toRingEquiv * α) := by
  obtain ⟨V,h,w,y⟩ := v.1
  have i := (marking_inertia V π).trans y
  obtain ⟨s,l,d⟩ : r ∈ mark π '' (Axis.stabilizing (Base Qb tt) V : Set Geom) :=
    i.symm ▸ (show r ∈ range (zp r) from ⟨_,K.zp_o_eq_self r⟩)
  apply b.center c h w (mark π) l
  rw [i,u s d]
  exact normalizer a e

end CatLib.Frobenius.Gln.Tripod
