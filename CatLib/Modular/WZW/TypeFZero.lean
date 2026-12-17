/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:13:24 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFSimple

/-! # Two coordinates detecting the F₄ zero-weight space -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open CategoryTheory DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.F4Vector
open WeightModule Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "D" => DynkinType.quantumDatum F₄ k
local notation "M" => F4Short.module26 k
local notation "B" => graph.basis (D) valid
local notation "δ" => graph.two (D)
local notation "V" => Weight.alcoveModule (vector hk)

/-- Raise by a simple root, then extract the corresponding root coordinate
in the short-root graph. Only the two short simple roots will be used. -/
def zeroCoord (i : Fin 4) : (V).obj.V →ₗ[ℂ] ℂ :=
  (B).coord (if i = 2 then 11 else 10) ∘ₗ
    (vectorIso hk).hom.val.hom.hom ∘ₗ (V).obj.ρ (dp (D) .pos i 1)

theorem zeroCoord_of_killed (i : Fin 4) (x : (V).obj.V)
    (h : (V).obj.ρ (dp (D) .pos i 1) x = 0) : zeroCoord hk i x = 0 := by
  rw [zeroCoord,LinearMap.comp_apply,LinearMap.comp_apply,h,map_zero,map_zero]

private theorem zeroCoord_apply (i : Fin 4) (x : (V).obj.V) :
    zeroCoord hk i x = (B).repr ((M).obj.ρ (dp (D) .pos i 1)
      ((vectorIso hk).hom.val.hom.hom x)) (if i = 2 then 11 else 10) := by
  exact congrArg (fun v => (B).repr v (if i = 2 then 11 else 10))
    ((vectorIso hk).hom.val.comm (dp (D) .pos i 1) x)

theorem zero_injective (x : (V).obj.V) (hx : (V).p.proj 0 x = x)
    (h₂ : zeroCoord hk 2 x = 0) (h₃ : zeroCoord hk 3 x = 0) : x = 0 := by
  let e := vectorIso hk
  let y := e.hom.val.hom.hom x
  have h : (M).p.proj 0 y = y :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm e.hom 0)) x).trans
      (congrArg e.hom.val.hom.hom hx)
  let u := (B).repr y 12
  let v := (B).repr y 13
  have eq : y = u • (B) 12 + v • (B) 13 := h.symm.trans (zero_span k y)
  rw [zeroCoord_apply] at h₂ h₃
  change (B).repr ((M).obj.ρ (dp (D) .pos 2 1) y) 11 = 0 at h₂
  change (B).repr ((M).obj.ρ (dp (D) .pos 3 1) y) 10 = 0 at h₃
  rw [eq,map_add,map_smul,map_smul,
    graph_action k (show arrow .pos 2 12 = some (11,1) by rfl),
    graph_action k (show arrow .pos 2 13 = some (11,0) by rfl)] at h₂
  rw [eq,map_add,map_smul,map_smul,
    graph_action k (show arrow .pos 3 12 = some (10,0) by rfl),
    graph_action k (show arrow .pos 3 13 = some (10,1) by rfl)] at h₃
  simp at h₂ h₃
  have he : u * ((δ) * (δ) - 1) = 0 := by linear_combination (δ) * h₂ - h₃
  have hu := (mul_eq_zero.mp he).resolve_right (determinant_ne k)
  have hv : v = 0 := by simpa [hu] using h₂
  rw [hu,hv,zero_smul,zero_smul,zero_add] at eq
  have hi : e.inv.val.hom.hom y = x :=
    congrArg (fun f : (V) ⟶ (V) => f.val.hom.hom x) e.hom_inv_id
  rw [← hi,eq,map_zero]

end CatLib.WZW.TypeF
