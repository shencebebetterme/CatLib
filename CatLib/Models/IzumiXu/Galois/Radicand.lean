/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:06:56 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Realization
public import CatLib.Models.IzumiXu.Galois.Parameters
public import CatLib.Models.IzumiXu.Galois.Change
import CatLib.FusionCategory.FusionMultiplicity.Symbols

/-! # Galois action on the eight coefficient coordinates

After fixing the two tensor invariants the only ambiguity is the sign
of the radical. With equal signs both recoupling matrices agree exactly.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory MonoidalCategory FusionMultiplicity FusionTable TensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Coeff
variable {s : Branch} {σ τ : ℂ ≃+* ℂ}

def radical (s : Branch) : ℂ := (Real.sqrt (3*t s) : ℂ)

theorem radical_sq (s : Branch) : radical s ^ 2 = 3 * (t s:ℂ) := by
  have := t_pos s
  unfold radical
  exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3 * t s)

theorem t_eq (h : parameter s σ = parameter s τ) : σ (t s : ℂ) = τ (t s : ℂ) := by
  have e : σ (d s) = τ (d s) := congrArg Prod.snd h
  simpa [d] using e

theorem radical_choice (h : parameter s σ = parameter s τ) :
    σ (radical s) = τ (radical s) ∨ σ (radical s) = -τ (radical s) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,← map_pow,radical_sq,map_mul,map_mul,map_ofNat,map_ofNat,t_eq h]

theorem value_same (h : parameter s σ = parameter s τ)
    (a : σ (radical s) = τ (radical s)) (x : R) :
    σ (value s x) = τ (value s x) := by
  have e : σ omega = τ omega := congrArg Prod.fst h
  unfold radical at a
  simp only [value,Coeff.realPart,ground,map_add,map_mul,map_intCast,t_eq h,e,a]

theorem value_flip (h : parameter s σ = parameter s τ)
    (a : σ (radical s) = -τ (radical s)) (x : R) :
    σ (value s x) = τ (value s (flip x)) := by
  have e : σ omega = τ omega := congrArg Prod.fst h
  unfold radical at a
  simp only [value,Coeff.realPart,ground,flip,Prod.fst_neg,Prod.snd_neg,
    Int.cast_neg,map_neg,map_add,map_mul,map_intCast,t_eq h,e,a]
  ring

theorem entry (s : Branch) (σ : ℂ ≃+* ℂ) (a b c d : Label)
    (x y : Path Label (Fin s.mult)) :
    (coefficients s σ).F a b c d x y =
    σ (value s ((channels s).supported (numerator s) a b c d x y)) / 72 := by
  change σ ((channels s).supported (F s) a b c d x y) = _
  unfold F
  rw [(evaluation s).forward,map_div₀,map_ofNat]
  rfl

theorem coefficients_eq (h : parameter s σ = parameter s τ)
    (a : σ (radical s) = τ (radical s)) : coefficients s σ = coefficients s τ := by
  apply Rules.Recoupling.ext
  intro i j l m
  ext x y
  unfold Rules.Recoupling.fMatrix
  rw [entry,entry,value_same h a]

end CatLib.IzumiXu.Galois
