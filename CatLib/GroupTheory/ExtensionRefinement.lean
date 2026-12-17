/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:20:47 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianForget

/-! # From an unobstructed self-dual extension to a quadratic group -/

@[expose] public section
noncomputable section
namespace CatLib
open ExtensionH2 ScalarCocycle Multiplicative
open scoped Classical
universe u
variable {B k : Type u} [CommGroup B] [Field k]
  {j l : scalarCocycles B (B →* kˣ)} {t : B → B → kˣ}
namespace SectionPairing
variable (h : SectionPairing j t) [Finite B] [IsAlgClosed k] [CharZero k]
local notation "E" => Crossed (law j)
local notation "P" => pairing (j := j) (t := t)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

include h

theorem nondegenerate (x : E) (e : ∀ y, P x y = 1) : x = 1 := by
  have r : x.right = 1 := by
    apply (CommGroup.forall_apply_eq_apply_iff B (M := k)).mp
    intro χ
    rw [map_one,← h.pairing_inl χ x,h.pairing_symm,e]
  let S := Crossed.extension (law j)
  have hx : x ∈ S.inl.range := by rw [S.range_inl_eq_ker_rightHom]; exact r
  obtain ⟨χ,rfl⟩ := hx
  have z : χ = 1 := MonoidHom.ext fun b => (h.pairing_inl χ ⟨1,b⟩).symm.trans (e _)
  rw [z,map_one]

/-- The vanishing obstruction gives a quadratic form on the actual
crossed product, with the chosen copy of the dual group as its marking. -/
theorem realize (z : ∀ x : twoTorsion B, j.val x x x / j.val 1 1 x = 1) :
    ∃ X : LagrangianExtension k B, X.ordinary.val = classes _ _ j := by
  obtain ⟨q,m,d⟩ := h.quadratic_refinement z
  let : CommGroup (E) := { (inferInstance : Group (E)) with mul_comm := h.comm }
  let S := Crossed.extension (law j)
  let e : E ≃ (B →* kˣ) × B := ⟨fun x => (x.left,x.right),fun x => ⟨x.1,x.2⟩,
    fun _ => rfl,fun _ => rfl⟩
  have size : Nat.card (E) = Nat.card B ^ 2 := by
    rw [Nat.card_congr e,Nat.card_prod,CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,pow_two]
  let : Finite (E) := Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero 2 Nat.card_pos.ne')
  let Q (x : E) := x.left x.right * q x.right
  have p (x y : E) : polarization Q x y = P x y := by
    change ((x.left * y.left * j.val x.right y.right) (x.right * y.right) *
      q (x.right*y.right)) / (Q x * Q y) = P x y
    rw [m,MonoidHom.mul_apply,MonoidHom.mul_apply,map_mul x.left,map_mul y.left]
    apply Additive.ofMul.injective
    simp only [pairing,Q,ofMul_mul,ofMul_div]
    abel
  have iso (x : E) (hx : x ∈ S.rightHom.ker) : Q x = 1 := by
    have a := m 1 1
    rw [one_mul,h.one,div_self',one_mul] at a
    simp only [Q,show x.right = 1 from hx,map_one,one_mul]
    exact mul_left_cancel (show q 1 * q 1 = q 1 * 1 by rw [← a,mul_one])
  have inv (x : E) : Q x⁻¹ = Q x := by
    have a : P 1 x = 1 := by
      have b := h.pairing_mul 1 1 x
      rw [one_mul] at b
      exact mul_left_cancel (show P 1 x * P 1 x = P 1 x * 1 by rw [← b,mul_one])
    have b : P x x = Q x * Q x := by
      unfold pairing
      rw [← d,pow_two]
      unfold Q
      ac_rfl
    have v := h.pairing_mul x⁻¹ x x
    rw [inv_mul_cancel,a,b,← p,polarization,inv_mul_cancel,iso 1 S.rightHom.ker.one_mem] at v
    apply Additive.ofMul.injective
    replace v := congrArg Additive.ofMul v
    simp only [ofMul_one,ofMul_mul,ofMul_div] at v ⊢
    linear_combination (norm := abel) v
  let M : PreMetricForm k (E) := ⟨Q,inv,fun x y z => by rw [p,p,p,h.pairing_mul]⟩
  let X : LagrangianExtension k B := {
    «E» := E
    form := M
    metric := fun x a => h.nondegenerate x (fun y => (p x y).symm.trans (a y))
    p := S.rightHom
    surjective := S.rightHom_surjective
    isotropic := iso
    size := size }
  let σ := Crossed.lift (law j)
  let τ : X.underlying.Section := ⟨σ,σ.rightInverse_rightHom⟩
  have f : X.factorSet τ = j := by
    apply Subtype.ext
    funext x y
    apply MonoidHom.ext
    intro w
    rw [X.factor_apply]
    change polarization Q (σ x * σ y / σ (x*y)) (σ w) = _
    rw [factor_spec,mul_div_cancel_right,p,Crossed.factor_lift]
    exact h.pairing_inl _ _
  exact ⟨X,(X.ordinary_eq τ).trans (congrArg (classes _ _) f)⟩

end SectionPairing
end CatLib
