/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:41:22 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.ResiduePentagon
public import CatLib.FusionCategory.GoodReduction.PentagonUnits
import Mathlib.Tactic.LinearCombination

/-! # Correcting an associator along one square-zero direction -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.Affine
set_option maxHeartbeats 650000

variable {I M S T k : Type} [Fintype I] [Fintype M]
    [CommRing S] [CommRing T] [Field k]

private theorem prod₃ {u : S} (hu : u * u = 0) (a b c d e f : S) :
    (a - u * d) * (b - u * e) * (c - u * f) =
      a*b*c - u * (d*b*c + a*e*c + a*b*f) := by
  linear_combination (a*e*f + d*b*f + d*e*c - u*d*e*f) * hu

private theorem prod₂ {u : S} (hu : u * u = 0) (a b c d : S) :
    (a - u * c) * (b - u * d) = a*b - u * (c*b + a*d) := by
  linear_combination c*d * hu

/-- In a square-zero direction the five-term derivative is exact. -/
theorem defect_sub_smul {u : S} (hu : u * u = 0) (F B : Triple I M S) :
    defect (F - u • B) = defect F - u • differential F B := by
  funext a b c d e x y s t i j r l m n
  simp only [defect, differential, long, short, Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,prod₃ hu]
  simp only [prod₂ hu,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem differential_map (ρ : S →+* k) (F B : Triple I M S) :
    differential (mapTriple ρ F) (mapTriple ρ B) = mapQuad ρ (differential F B) := by
  funext a b c d e x y s t i j r l m n
  simp [differential,long,short,mapTriple,mapQuad,map_sum]

variable {π : S →+* T} {ρ : S →+* k} (hk : ResidueKernel π ρ)

omit [Fintype I] [Fintype M] in
theorem reduction_sub_smul (u : RingHom.ker π) (F B : Triple I M S) :
    mapTriple π (F - u.val • B) = mapTriple π F := by
  funext a b c d p q
  simp [mapTriple,show π u.val = 0 from u.property]

/-- On the small kernel the error changes by the residue derivative times
the chosen kernel element. No embedding of the residue field is needed. -/
theorem obstruction_sub_smul (r : T →+* k) (hρ : r.comp π = ρ)
    {F : Triple I M S} (h : defect (mapTriple π F) = 0)
    (u : RingHom.ker π) (B : Triple I M S) :
    letI := hk.moduleKer
    let h' : defect (mapTriple π (F - u.val • B)) = 0 := by rw [reduction_sub_smul,h]
    obstruction h' = obstruction h -
      mapQuad (fun x : k => x • u) (differential (mapTriple ρ F) (mapTriple ρ B)) := by
  let := hk.moduleKer
  have hu : ρ u.val = 0 := by rw [← hρ,RingHom.comp_apply,show π u.val = 0 from u.property,map_zero]
  have sq : u.val * u.val = 0 := hk.small _ _ hu u.property
  funext a b c d e x y s t i j r₀ l m n
  apply Subtype.ext
  simp only [obstruction,defect_sub_smul sq,differential_map,mapQuad,Pi.sub_apply,Pi.smul_apply,
    Submodule.coe_sub,hk.smul_val,smul_eq_mul,mul_comm]

end CatLib.FusionMultiplicity.PentagonCoordinates
