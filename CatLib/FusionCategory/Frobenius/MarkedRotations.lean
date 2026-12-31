/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:59:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FramePrimitiveGap
public import CatLib.FusionCategory.Frobenius.PeriodByPrimitives
public import CatLib.FusionCategory.Frobenius.ProfiniteSubstitution

/-! # The two orientations of a marked rotation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Primitive
open Spectrum
variable {G : Type} [Group G] {V H : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ G V} {σ : G →* G}
    {U : End ℂ V} {A : (End ℂ H)ˣ} {B : G → H →ₗ[ℂ] V} {g k x y : G}

open Sphere groupCohomology
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [T2Space G]
    {f : FreePair} {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {p : Ordered r 4 →* G}

def forward (f : FreePair) := evaluate first (f⁻¹ * second * f)

/-- One step between two trees. The same change of generators applies
regardless of the number of strands in the three blocks. -/
structure Turn (σ : G →* G) (f : FreePair) (g k x y : G) : Prop where
  start : moves σ g x x
  finish : moves σ k y y
  edge : k = evaluate x y f * g

omit [T2Space G] in
theorem Turn.rev (a : Turn σ f g k x y) (flip : evaluate second first f = f⁻¹) :
    Turn σ f k g y x := by
  refine ⟨a.finish,a.start,?_⟩
  have e := evaluate_map (evaluate x y) second first f
  rw [flip,map_inv,evaluate_second,evaluate_first] at e
  rw [← e,a.edge,inv_mul_cancel_left]

theorem Turn.action (a : Turn σ f g k x y) (c : Continuous σ) (z : FreePair) :
    moves σ g (evaluate x y z) (evaluate x y (forward f z)) := by
  have j : moves σ g y ((evaluate x y f)⁻¹ * y * evaluate x y f) := by
    apply mul_left_cancel (a := evaluate x y f)
    rw [← mul_assoc,← a.edge,a.finish,a.edge]
    group
  let P (z : FreePair) := moves σ g (evaluate x y z) (evaluate x y (forward f z))
  refine free_induction P z (isClosed_eq
    (continuous_const.mul (c.comp (evaluate x y).continuous))
    (((evaluate x y).continuous.comp (forward f).continuous).mul continuous_const)) ?_ ?_ ?_ ?_ ?_
  · simpa only [P,forward,evaluate_first] using a.start
  · simpa only [P,forward,evaluate_second,map_mul,map_inv] using j
  · simp [P,moves]
  · intro u v hu hv
    unfold P moves at *
    rw [map_mul,map_mul,map_mul,map_mul,← mul_assoc,hu,mul_assoc,hv,mul_assoc]
  · intro u hu
    unfold P moves at *
    rw [map_inv,map_inv,map_inv,map_inv]
    exact (show SemiconjBy g (σ (evaluate x y u)) (evaluate x y (forward f u)) from hu).inv_right

omit [T2Space G] in
theorem from_loops (a : p (Four.zero r) = x) (b : p (Four.one r) = y)
    (w : FreeGroup (Fin 2)) : evaluate x y (incl _ w) = p (Coordinates.loops r w) := by
  have e : pairHom x y = p.comp (Coordinates.loops r) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [Coordinates.loops,a,b]
  rw [evaluate_incl,e,MonoidHom.comp_apply]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem loops_onto (r : ℕ) : Surjective (Coordinates.loops r) := by
  intro g
  change g ∈ (Coordinates.loops r).range
  have e : (Coordinates.loops r).range = ⊤ := by
    apply top_unique
    rw [← Four.generate]
    apply (Subgroup.closure_le _).mpr
    rintro _ (rfl|rfl|e)
    · exact ⟨_,pairHom_first _ _⟩
    · exact ⟨_,pairHom_second _ _⟩
    exact e.elim
  rw [e]; trivial

end Primitive

end CatLib.Frobenius.Growth
