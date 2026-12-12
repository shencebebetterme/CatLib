import CatLib.TQFT.TorusHolonomy
import Mathlib.Data.Fintype.BigOperators

/-! # Flat fields on the three-torus -/

noncomputable section
open CatLib.TQFT.FiniteGauge Multiplicative
open scoped Classical

section
variable {G : Type*} [Group G]

example (ρ : (Fin 3 → Multiplicative ℤ) →* G) :
    Commute (ρ (Pi.mulSingle 0 (ofAdd 1))) (ρ (Pi.mulSingle 2 (ofAdd 1))) := by
  simpa only [torusHolonomy_apply] using (torusHolonomy (Fin 3) G ρ).property 0 2

example (f : Fin 3 → G) (h : ∀ i j, Commute (f i) (f j)) :
    ∃ ρ : (Fin 3 → Multiplicative ℤ) →* G, ∀ i, ρ (Pi.mulSingle i (ofAdd (-1))) = (f i)⁻¹ := by
  refine ⟨(torusHolonomy (Fin 3) G).symm ⟨f, h⟩, fun i => ?_⟩
  rw [torusHolonomy_symm_mulSingle, zpow_neg_one]

end

section
variable {G : Type*} [CommGroup G]

example [Fintype G] :
    letI := Fintype.ofEquiv (Fin 3 → G) (commTorusHolonomy (Fin 3) G).symm
    Fintype.card ((Fin 3 → Multiplicative ℤ) →* G) = Fintype.card G ^ 3 := by
  let := Fintype.ofEquiv (Fin 3 → G) (commTorusHolonomy (Fin 3) G).symm
  rw [Fintype.card_congr (commTorusHolonomy (Fin 3) G), Fintype.card_pi_const]

example (f : Fin 3 → G) :
    (commTorusHolonomy (Fin 3) G).symm f (fun _ => ofAdd 1) = ∏ i, f i := by
  simp [commTorusHolonomy_symm_apply]

end

#print axioms torusHolonomy
#print axioms torusHolonomy_apply
#print axioms torusHolonomy_symm_mulSingle
#print axioms torusHolonomy_comp
#print axioms torusHolonomy_conj
#print axioms commTorusHolonomy
#print axioms commTorusHolonomy_apply
#print axioms commTorusHolonomy_symm_apply
