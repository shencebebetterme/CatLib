/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:22:11 +08:00
-/
import integrations.gln.ArcCenters
import CatLib.FusionCategory.Frobenius.SeparableReduction

/-! # Specializing an invariant into the arithmetic fixed field -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation External.Companion.Affine External.Companion.Affine.Jets
open HE FunctionFieldLFunctionRoots₂
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open Polynomial
variable {k J : Type} [Field k] {N : OpenNormalSubgroup (GK (RatFunc k))}
    {f : J → k[X]} {p n : ℕ} [Fact p.Prime] [CharP k p]
    {b D : MvPolynomial J k} {s : LiftRing (MvPolynomial J k)}
    {P : Polynomial (MvPolynomial J k)}
local notation "Ω₀" => Cl (RatFunc k)
local notation "R₀" => MvPolynomial J k
local notation "S₀" => LiftRing R₀
local notation "inc" => algebraMap R₀ S₀

theorem arith_mem (y : S₀ →+* Ω₀)
    (above : ∀ r, y (inc r) = algebraMap (RatFunc k) Ω₀ (Line.parameter f r))
    (ne : Line.parameter f b ≠ 0)
    (e : eval₂ inc (s^(p^(n+1))) P = inc b ^ (p^(n+1)) * s)
    (fixed : ∀ σ ∈ N, ∀ g : Deck R₀, σ (y (g • s)) = y (g • s)) (g : Deck R₀) :
    y (g • s) ∈ arith N := by
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  refine ⟨(IntermediateField.mem_fixedField_iff _ _).mpr fun σ h => fixed σ h g,?_⟩
  apply (mem_separableClosure_iff (F := RatFunc k) (E := Ω₀)).mpr
  have eq := apply_equation y g e
  rw [show y.comp inc = (algebraMap (RatFunc k) Ω₀).comp (Line.parameter f) from
    RingHom.ext above,above] at eq
  exact power_separable p n (Line.parameter f) P (pow_mem (RingHom.mem_range_self _ _) _)
    (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap (RatFunc k) Ω₀).injective).mpr ne)) eq

end CatLib.Frobenius.Gln.TameLine
