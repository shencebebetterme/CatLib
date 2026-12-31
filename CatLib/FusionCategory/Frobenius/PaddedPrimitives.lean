/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:18:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralPrimitives
public import CatLib.FusionCategory.Frobenius.SemisimpleCharacter
public import CatLib.RepresentationTheory.Chevalley

/-! # Adding a trivial summand to a four-point test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Coordinates.Test
open Sphere Hodge.Weighted groupCohomology
variable {r ℓ : ℕ} [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ) (α : FreePair → FreePair)
    {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The same scalar functional works on a summand. Padding by the
trivial system keeps all extra spectral prescriptions on that summand. -/
theorem pad (t : Test r V) (e : (V × U) ≃ₗ[ℂ] W) :
    ∃ T : Test r W, ∀ μ : Hodge.Weighted.Weights (Ordered r 4),
      T.Accepts κ α (lift μ T.b.val) → t.Accepts κ α (lift μ t.b.val) := by
  let π := Representation.trivial ℂ (Ordered r 4) U
  have ss : π.IsSemisimpleRepresentation := by
    apply RepresentationTheory.semisimple_of_finite_image
    apply (Set.finite_singleton (1 : Module.End ℂ U)).subset
    rintro _ ⟨g,rfl⟩
    exact Set.mem_singleton_iff.mpr rfl
  let ρ := Diagonal.assemble e t.rep π
  let L := e.toLinearMap.comp (LinearMap.inl ℂ V U)
  let P := (LinearMap.fst ℂ V U).comp e.symm.toLinearMap
  have k (v : V) : P (L v) = v := congrArg Prod.fst (e.symm_apply_apply (v,0))
  have l (g) (v) : L (t.rep g v) = ρ g (L v) := by
    change e (_,0) = e (t.rep.prod π g (e.symm (e (v,0))))
    rw [e.symm_apply_apply]
    rfl
  have p (g) (w) : P (ρ g w) = t.rep g (P w) := by
    change (e.symm (e (t.rep.prod π g (e.symm w)))).1 = _
    rw [e.symm_apply_apply]
    rfl
  have u (g) (w) : diff ρ w g = L (diff t.rep (P w) g) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective w
    change e (t.rep.prod π g (e.symm (e (x,y)))) - e (x,y) =
      e (diff t.rep (e.symm (e (x,y))).1 g,0)
    rw [e.symm_apply_apply,← map_sub]
    change e (t.rep g x - x,y-y) = _
    rw [sub_self]; rfl
  let b : cocycles₁ (Rep.of ρ) := ⟨fun g => L (t.b g),(mem_cocycles₁_iff _).mpr fun g h => by
    have m : t.b (g*h) = t.rep g (t.b h) + t.b g := (mem_cocycles₁_iff _).mp t.b.property g h
    rw [m,map_add,l]⟩
  let T : Test r W := ⟨ρ,Diagonal.assemble_ss e t.ss ss,b⟩
  refine ⟨T,fun μ h => ?_⟩
  have el : P (lift μ T.b.val) = lift μ t.b.val := by
    rw [lift_map]
    exact congrArg (lift μ) (funext fun g => k (t.b g))
  rw [← el]
  refine ⟨?_,project h.core P p (fun g => k (t.b g)),?_⟩
  · have m := congrArg P h.start
    rw [diff,map_sub] at m
    exact (congrArg (· - P (lift μ T.b.val)) (p _ _).symm).trans
      (m.trans (k (t.b (Four.zero r))))
  intro a
  have m : T.Prescribed κ α := by
    refine ⟨fun w => ?_,a.reads.map L,?_⟩
    · change Reads κ α Spectrum.circle (diff ρ w)
      rw [show diff ρ w = _ from funext fun g => u g w]
      exact (a.level (P w)).map L
    change L (t.b _) = 0
    rw [a.start,map_zero]
  rw [h.extra m,map_zero]

theorem of_rank (t : Test r V) {d : ℕ} (le : finrank ℂ V ≤ d) :
    ∃ T : Test r (Fin d → ℂ), ∀ μ : Hodge.Weighted.Weights (Ordered r 4),
      T.Accepts κ α (lift μ T.b.val) → t.Accepts κ α (lift μ t.b.val) := by
  let U := Fin (d-finrank ℂ V) → ℂ
  have e : finrank ℂ (V × U) = finrank ℂ (Fin d → ℂ) := by
    rw [finrank_prod,finrank_fin_fun,finrank_fin_fun]; omega
  exact pad κ α t (LinearEquiv.ofFinrankEq _ _ e)

end Coordinates.Test

end CatLib.Frobenius.Growth
