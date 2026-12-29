/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:48:16 +08:00
-/
module

public import CatLib.Models.RepS3.Pentagon
public import CatLib.FusionCategory.FSymbol.Gauge

/-! # Choosing the trivalent bases for S₃ fusion

The recoupling on the unit output of three planes is unchanged by every
change of vertex bases. Four other coefficients can be fixed at once.
The off-diagonal entry used to do so is forced to be nonzero by two
pentagons and the row inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3.Symbols
open FSymbol FusionMat
set_option maxHeartbeats 1000000

abbrev Gauge := Fin 3 → Fin 3 → Fin 3 → ℂˣ

/-- Scalar comparing the two three-plane trees with trivial output. -/
def phase (F : Table) := F 2 2 2 0 2 2

theorem phase_gauge (F : Table) (g : Gauge) : phase (gauge g F) = phase F := by
  simp only [phase,FSymbol.gauge,Units.val_mul,Units.val_inv_eq_inv_val]
  have := (g 2 2 0).ne_zero
  have := (g 2 2 2).ne_zero
  field_simp

/-- Four independent gauge conditions. -/
structure Fixed (F : Table) : Prop where
  sign_sign : F 1 1 2 2 0 2 = 1
  sign_plane : F 1 2 2 1 2 0 = 1
  middle : F 2 1 2 0 2 2 = 1
  corner : F 2 2 2 2 0 2 = F 2 2 2 0 2 2

private def changeBasis (b e m z a : ℂˣ) : Gauge
  | 1,1,0 => b⁻¹
  | 2,1,2 => m⁻¹
  | 2,2,0 => z / a
  | 2,2,1 => z / a / e
  | _,_,_ => 1

variable {F G : Table} (h : Coherent N F G 0)
include h

theorem phase_ne : F 2 2 2 0 2 2 ≠ 0 :=
  h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)

theorem corner_ne : F 2 2 2 2 0 2 ≠ 0 := by
  have l : ∀ {t u y}, N t u y → F 0 t u y t y = 1 :=
    h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 unit_left
  have a := h.2.1 2 2 2 2 2 0 2 2 0
  have b := h.2.1 2 2 2 2 2 0 2 2 1
  simp (disch := decide +kernel) only [Fin.sum_univ_three, h.1.eq_zero, l,
    mul_zero, zero_add, add_zero, one_mul] at a b
  intro z
  simp only [z, zero_mul] at a b
  have v := h.2.2.1.1 2 2 2 2 0 0
  rw [ite_eq_left (by decide), Fin.sum_univ_three, a, b, z] at v
  simp at v

/-- Every coherent solution admits a unital gauge satisfying `Fixed`. -/
theorem fix : ∃ g : Gauge, UnitalGauge 0 g ∧ Fixed (gauge g F) := by
  have b : F 1 1 2 2 0 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have e : F 1 2 2 1 2 0 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have m : F 2 1 2 0 2 2 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
  have a := corner_ne h
  have z := phase_ne h
  let g := changeBasis (Units.mk0 _ b) (Units.mk0 _ e) (Units.mk0 _ m)
    (Units.mk0 _ z) (Units.mk0 _ a)
  refine ⟨g, fun s => by fin_cases s <;> exact ⟨rfl,rfl⟩, ?_⟩
  constructor
  · simp [g, changeBasis, FSymbol.gauge, b]
  · simp only [g, changeBasis, FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_one, Units.val_mk0, div_eq_mul_inv]
    field_simp
  · simp only [g, changeBasis, FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_one, Units.val_mk0, div_eq_mul_inv]
    field_simp
  · change gauge g F 2 2 2 2 0 2 = phase (gauge g F)
    rw [phase_gauge]
    simp only [g, changeBasis, FSymbol.gauge, phase, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_one, Units.val_mk0, div_eq_mul_inv]
    field_simp

theorem rescale {g : Gauge} (hg : UnitalGauge 0 g) :
    Coherent N (gauge g F) (gaugeInverse g G) 0 :=
  ⟨h.1.gauge g, h.2.1.gauge g, h.2.2.1.gauge g, h.2.2.2.1.gauge hg,
    unit_left, unit_right⟩

end CatLib.RepS3.Symbols
