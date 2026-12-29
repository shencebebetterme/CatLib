/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:08:47 +08:00
-/
module

public import CatLib.FusionCategory.Transitive.Perron
public import CatLib.Modular.Transitive.AlcovePhase
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # Transitivity from the unlabelled even fusion ring at a prime -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory SlTwo
open scoped Classical
set_option maxHeartbeats 900000
variable {k p : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C]
set_option backward.isDefEq.respectTransparency false

theorem phase_three (hk : 3 ≤ k) :
    (qdim k (evenWeight k ⟨1,by omega⟩) : ℂ) = 1 + (phase k)^2 + ((phase k)^2)⁻¹ := by
  rw [phase_qdim]
  have t := EvenRows.row_three (phase_primitive k) (n := 1) (by omega) (by omega)
  rw [pow_one,pow_one] at t
  exact t

private theorem inj_cos {x : ℂ} (h : IsPrimitiveRoot x (k+2)) (hk : k % 2 = 1)
    (i j : Fin (k/2+1))
    (e : 1 + x^(i.val+1) + (x^(i.val+1))⁻¹ = 1 + x^(j.val+1) + (x^(j.val+1))⁻¹) :
    i = j := by
  have nx := h.ne_zero (by omega)
  have a := pow_ne_zero (i.val+1) nx
  have b := pow_ne_zero (j.val+1) nx
  rcases (EvenRows.trace_iff a b).mp e with q|q
  · exact Fin.ext (Nat.succ.inj (h.pow_inj (by omega) (by omega) q))
  have l := h.dvd_of_pow_eq_one (i.val+1+(j.val+1)) (by rw [pow_add,q,inv_mul_cancel₀ b])
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) l).elim

theorem even_independent (hk : 3 ≤ k) (pr : (k+2).Prime)
    (e : Fin (k/2+1) ≃ SimpleClass C) (tab : categoryTable ℂ e = evenTable k) :
    Independent C := by
  let := Fintype.ofEquiv _ e
  let χ := Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
  let j : Fin (k/2+1) := ⟨1,by omega⟩
  have a : χ (simpleBasis ℂ (e j)) = 1 + phase k ^ 2 + (phase k ^ 2)⁻¹ := by
    rw [simpleBasis_apply]
    rw [show χ (GrothendieckRing.of (e j).rep) = (fusionFPDim ℂ (e j).rep : ℂ) by simp [χ]]
    rw [← categoryTable_fpDim ℂ e,tab,evenTable_fpDim]
    exact phase_three hk
  have p (i : Fin (k/2+1)) : (k+2).Coprime (i.val+1) :=
    pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  choose σ w using fun i => CyclotomicProjection.power_automorphism pr.pos (p i)
  let f (i : SimpleClass C) := (σ (e.symm i)).toRingHom.comp χ
  have inj : Function.Injective f := by
    intro l m b
    have t := DFunLike.congr_fun b (simpleBasis ℂ (e j))
    change σ (e.symm l) _ = σ (e.symm m) _ at t
    rw [a,map_add,map_add,map_add,map_add,map_one,map_one,map_inv₀,map_inv₀,
      w _ _ (phase_primitive k).pow_eq_one,w _ _ (phase_primitive k).pow_eq_one] at t
    have odd := pr.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at odd
    exact e.symm.injective (inj_cos (phase_primitive k) (by omega) _ _ t)
  have u := CharacterOrbit.independent (simpleBasis ℂ) χ f inj (fun i => ⟨σ (e.symm i),fun _ => rfl⟩)
  simpa [Independent,χ,simpleBasis_apply] using u

end CatLib.Transitive
