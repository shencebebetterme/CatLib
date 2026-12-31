/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:29:06 +08:00
-/
import integrations.gln.TripodWeights
import CatLib.FusionCategory.Frobenius.WeightedWords
import Lean.Util.CollectAxioms

/-! # The five evaluations on double crossings

The lift from three Artin generators is adapted from
AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/BraidRelations/Cabling.lean
of constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Growth
variable {m : ProfiniteInt₃} {f : F2}

theorem ev_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] (x y : G) (w : F2) :
    Growth.evaluate x y w = ev x y w :=
  K.f2_ext (Growth.evaluate x y) (ev x y)
    ((evaluate_first _ _).trans (K.ev_x _ _).symm)
    ((evaluate_second _ _).trans (K.ev_y _ _).symm) w

theorem left_cable {G : Type} [Group G] (x y : G) (h : x*y*x = y*x*y) :
    x^2 * (y*x^2*y⁻¹) = x*y^2*x := by
  calc
    _ = x * (x*y*x) * x * y⁻¹ := by simp only [sq,mul_assoc]
    _ = x * (y*x*y) * x * y⁻¹ := by rw [h]
    _ = x*y * (x*y*x) * y⁻¹ := by simp only [mul_assoc]
    _ = x*y^2*x := by rw [h,sq]; group

theorem right_cable {G : Type} [Group G] (x y : G) : y*x^2*y⁻¹*y^2 = y*x^2*y := by group

theorem five (h : IsGrothendieckTeichmullerPair m f) : PentagonWord f := by
  refine ⟨fun _ _ _ _ _ _ _ x => (ev_eq _ _ _).trans (K.ev_der (Commute.one_right _) h.der),
    fun _ _ _ _ _ _ _ x => (ev_eq _ _ _).trans (K.ev_der (Commute.one_left _) h.der),?_⟩
  intro G _ _ _ _ _ _ a b c e d v
  have rel : ∀ r ∈ artinBraidRelations 3, FreeGroup.lift ![a,b,c] r = 1 := by
    rintro _ ⟨i,j,⟨p,rfl⟩|⟨p,rfl⟩⟩ <;>
      simp only [map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one] <;>
      fin_cases i <;> fin_cases j <;> try (exfalso; revert p; decide)
    exacts [e,d,v]
  let t : Hat (Br 3) →ₜ* G := Hat.lift (PresentedGroup.toGroup rel)
  have s (i) : t (sg i) = ![a,b,c] i := by
    simp only [t,sg,Hat.lift_of,PresentedGroup.toGroup.of]
  have u := congrArg t h.five
  simp only [map_mul,K.ev_map,x12,x23,pureBraidGenerator34,x13,x24,map_pow,map_inv,s,
    show ![a,b,c] (0 : Fin 3) = a from rfl,show ![a,b,c] (1 : Fin 3) = b from rfl,
    show ![a,b,c] (2 : Fin 3) = c from rfl,left_cable _ _ e,left_cable _ _ d,right_cable] at u
  simpa only [ev_eq] using u

end CatLib.Frobenius.Gln.Tripod
