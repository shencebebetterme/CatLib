/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:53:25 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.ScalarFunctors
public import Mathlib.Tactic.Abel

/-! # The factor set and the explicit associator of the dual group -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

namespace Section

variable (u : Section π)

/-- Conjugation action on the normal subgroup. -/
def conjugate (x : K) : π.ker →* π.ker where
  toFun h := ⟨u.rep x * h.val * (u.rep x)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,show π h.val = 1 from h.property,
      mul_one,map_inv,mul_inv_cancel]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

theorem conjugate_eq (x : K) (h : π.ker) :
    u.conjugate x h = u.κ x h.val := by
  apply Subtype.ext
  change u.rep x * h.val * (u.rep x)⁻¹ = u.rep x * h.val * (u.rep (x * π h.val))⁻¹
  rw [show π h.val = 1 from h.property,mul_one]

end Section

namespace Data
variable (t : Data π q ω θ) (u : Section π) (s : Section q)

theorem tildeν_ker (x y z : K) (h : π.ker) :
    t.tildeν u s x y z h.val = t.ν u s x y (u.conjugate z h) := by
  have e := t.tildeν_cocycle u s x y 1 (u.rep z) h.val
  rw [one_mul,u.proj,← u.decompose z h.val,← t.tildeν_cocycle,
    show π (u.κ z h.val).val = 1 from (u.κ z h.val).property,
    show π h.val = 1 from h.property,mul_one,mul_one,mul_comm _ (t.tildeν u s x y 1 (u.rep z))] at e
  rw [u.conjugate_eq]
  exact mul_left_cancel e

/-- Corollary 4.3, with the right action by conjugation on characters. -/
theorem factor_cocycle (x y z : K) :
    (t.ν u s x y).comp (u.conjugate z) * t.ν u s (x*y) z =
      t.ν u s x (y*z) * t.ν u s y z := by
  ext h
  have e := t.tildeν_product u s x y z 1 h.val
  rw [mul_one,t.tildeν_ker u s x y z h] at e
  exact e

/-- The multiplication (21) expressed on the intrinsic group. -/
theorem rho_mul (b c : B) :
    t.ρ u s (b*c) = t.ν u s (q b) (q c) * (t.ρ u s b).comp (u.conjugate (q c)) * t.ρ u s c := by
  ext h
  have law : t.ζ u b (q c) h.val * t.ζ u c 1 h.val = t.ζ u (b*c) 1 h.val := by
    have e := (t.normalized u).productLaw b c 1 h.val
    rw [show π h.val = 1 from h.property,mul_one,mul_one,div_self',div_eq_one] at e
    exact e
  change t.ζ u (b*c) 1 h.val / t.η u s (q (b*c)) 1 h.val =
    t.tildeν u s (q b) (q c) 1 h.val * t.ρ u s b (u.conjugate (q c) h) *
      (t.ζ u c 1 h.val / t.η u s (q c) 1 h.val)
  rw [← law,zeta_formula t u s b,← u.conjugate_eq,map_mul,tildeν,mul_one]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

/-- The explicit coefficient in Naidu (24). -/
def varpi (b c d : B) : A :=
  t.tildeν u s (q b) (q c) 1 (u.rep (q d)) * t.ρ u s b (u.factor (q c) (q d))

theorem varpi_eq (b c d : B) : t.varpi u s b c d = t.scalar u b c d := by
  change _ = t.ζ u b (q c) (u.rep (q d))
  rw [zeta_formula t u s b,varpi,tildeν,mul_one]
  simp only [η,ζ,normalized_rep,mul_one,div_one,Section.factor]

theorem varpi_gauge : IsAssociatorGauge θ (t.varpi u s)
    (fun b c => ((t.normalized u).f b c 1)⁻¹) := by
  intro b c d
  rw [varpi_eq]
  exact t.scalar_gauge u b c d

theorem varpi_cocycle (hθ : IsAssociatorCocycle θ) : IsAssociatorCocycle (t.varpi u s) := by
  rw [show t.varpi u s = t.scalar u from funext fun b => funext fun c => funext (t.varpi_eq u s b c)]
  exact t.scalar_cocycle u hθ

end Data

end CatLib.Naidu
