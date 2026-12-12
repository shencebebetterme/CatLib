import CatLib.TQFT.GaugeCircle

/-! Circle holonomy for a finite gauge target, allowing an infinite source. -/

open CatLib.TQFT.FiniteGauge Multiplicative

variable (Γ G : Type*) [Group Γ] [Group G]

example (f : Multiplicative ℤ →* G) : cyclicHolonomy G f = f (ofAdd 1) := rfl

example (ρ : Γ →* G) (g : G) (h : ∀ a, Commute g (ρ a)) (a : Γ) :
    (circleHolonomy Γ G).symm ⟨ρ, g, h⟩ (a, ofAdd (-1)) = ρ a * g⁻¹ := by
  rw [circleHolonomy_symm_apply]
  simp

example [Group.FG Γ] [Finite G] : Finite (Γ →* G) := finite_hom_of_fg Γ G

example (f : Γ × Multiplicative ℤ →* G) (a : Γ) :
    Commute (f (1, ofAdd 1)) (f (a, 1)) :=
  (circleHolonomy Γ G f).2.property a

#print axioms CatLib.TQFT.FiniteGauge.cyclicHolonomy
#print axioms CatLib.TQFT.FiniteGauge.circleHolonomy
#print axioms CatLib.TQFT.FiniteGauge.finite_hom_of_fg
