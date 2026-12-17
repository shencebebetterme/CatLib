/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:56:20 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Simple
public import CatLib.Modular.WZW.DiagonalMultiplicity

/-! # Bounding diagonal multiplicity for the E₈ adjoint product -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector
open WeightModule Module MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "D" => DynkinType.quantumDatum E₈ k
local notation "M" => E8Adjoint.adjoint k
local notation "B" => graph.basis (D) valid
local notation "δ" => graph.two (D)
local notation "V" => Weight.alcoveModule (adjoint hk)

/-- Raise by a simple root, then extract the corresponding root coordinate
in the adjoint graph. -/
def zeroCoord (i : Fin 8) : (V).obj.V →ₗ[ℂ] ℂ :=
  (B).coord (simple i) ∘ₗ
    (adjointIso hk).hom.val.hom.hom ∘ₗ (V).obj.ρ (dp (D) .pos i 1)

theorem zeroCoord_of_killed (i : Fin 8) (x : (V).obj.V)
    (h : (V).obj.ρ (dp (D) .pos i 1) x = 0) : zeroCoord hk i x = 0 := by
  rw [zeroCoord,LinearMap.comp_apply,LinearMap.comp_apply,h,map_zero,map_zero]

private theorem zeroCoord_apply (i : Fin 8) (x : (V).obj.V) :
    zeroCoord hk i x = (B).repr ((M).obj.ρ (dp (D) .pos i 1)
      ((adjointIso hk).hom.val.hom.hom x)) (simple i) := by
  exact congrArg (fun v => (B).repr v (simple i))
    ((adjointIso hk).hom.val.comm (dp (D) .pos i 1) x)

theorem zeroCoord_injective (x : (V).obj.V) (hx : (V).p.proj 0 x = x)
    (hz : ∀ i, zeroCoord hk i x = 0) : x = 0 := by
  let e := adjointIso hk
  let y := e.hom.val.hom.hom x
  have h : (M).p.proj 0 y = y :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm e.hom 0)) x).trans
      (congrArg e.hom.val.hom.hom hx)
  let u := fun j => (B).repr y (zeroVertex j)
  have eq : y = zeroVector k u := h.symm.trans (zero_span k y)
  have hu : u = 0 := by
    apply output_zero (δ) (E8Adjoint.two_ne k _) (determinant_ne k (by omega))
    intro i
    have hi := hz i
    rw [zeroCoord_apply] at hi
    change (B).repr ((M).obj.ρ (dp (D) .pos i 1) y) (simple i) = 0 at hi
    rw [eq,zero_raise] at hi
    simpa using hi
  have hi : e.inv.val.hom.hom y = x :=
    congrArg (fun f : (V) ⟶ (V) => f.val.hom.hom x) e.hom_inv_id
  rw [← hi,eq,hu]
  simp [zeroVector]

theorem diagonal_bound (a : Weight .E₈ k) :
    finrank ℂ (a.integrableModule ⟶ a.integrableModule ⊗ (adjoint hk).integrableModule) ≤
      (Finset.univ.filter fun i => a.val i ≠ 0).card := by
  obtain ⟨L,inj,hz,he⟩ := Weight.diagonal_embedding (show 1 ≤ k by omega) a (adjoint hk)
  let J := {i : Fin 8 // a.val i ≠ 0}
  let U := LinearMap.pi (fun i : J => (zeroCoord hk i.val).comp L)
  have h : Function.Injective U := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    have all (i : Fin 8) : zeroCoord hk i (L f) = 0 := by
      by_cases hi : a.val i = 0
      · exact zeroCoord_of_killed hk _ _ (he _ hi f)
      · exact congrFun hf ⟨i,hi⟩
    exact inj ((zeroCoord_injective hk _ (hz f) all).trans (map_zero _).symm)
  refine (LinearMap.finrank_le_finrank_of_injective h).trans_eq ?_
  rw [finrank_pi_fintype]
  simp only [finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_id, mul_one]
  unfold J
  rw [Fintype.card_subtype]

end CatLib.WZW.TypeE8
