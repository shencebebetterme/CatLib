/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:39:20 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonDifferential
public import CatLib.AlgebraicGeometry.ResidueKernel

/-! # Linearizing the pentagon obstruction over a small extension -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.Affine
set_option maxHeartbeats 1100000

variable {I M S T k : Type} [Fintype I] [Fintype M]
    [CommRing S] [CommRing T] [Field k]
    {π : S →+* T} {ρ : S →+* k} {F : Triple I M S}

def mapTriple {R : Type} (f : S → R) (B : Triple I M S) : Triple I M R :=
  fun a b c d p q => f (B a b c d p q)

def mapQuad {R U : Type} (f : R → U) (P : Quad I M R) : Quad I M U :=
  fun a b c d e x y s t i j r l m n => f (P a b c d e x y s t i j r l m n)

theorem map_defect (π : S →+* T) (F : Triple I M S) :
    defect (mapTriple π F) = mapQuad π (defect F) := by
  funext a b c d e x y s t i j r l m n
  simp [mapQuad,mapTriple,defect,map_sum]

/-- If the reduction is associative then the error lives in the small kernel. -/
def obstruction (h : defect (mapTriple π F) = 0) : Quad I M (RingHom.ker π) :=
  fun a b c d e x y s t i j r l m n =>
    ⟨defect F a b c d e x y s t i j r l m n,by
      rw [map_defect] at h
      exact congrArg (fun p : Quad I M T => p a b c d e x y s t i j r l m n) h⟩

theorem supported_obstruction [DecidableEq I] [DecidableEq M] {N : Rules I M}
    (ha : Admissible N F) (h : defect (mapTriple π F) = 0) : Supported N (obstruction h) := by
  intro a b c d e x y s t i j r l m n hn
  apply supported_defect ha
  exact fun he => hn (Subtype.ext he)

theorem closed_obstruction (hk : ResidueKernel π ρ) (h : defect (mapTriple π F) = 0) :
    letI := hk.moduleKer
    Closed (mapTriple ρ F) (obstruction h) := by
  let := hk.moduleKer
  intro a b c d e f x y z s t u i j r l m n o p
  apply Subtype.ext
  simp only [mapTriple,← map_mul,Submodule.coe_add,Submodule.coe_sum,hk.smul_val]
  exact closed_defect F a b c d e f x y z s t u i j r l m n o p

theorem Closed.map {E : Type} [AddCommGroup E] [Module k E]
    {A : Triple I M k} {P : Quad I M E} (hc : Closed A P) (f : E →ₗ[k] k) :
    Closed A (mapQuad f P) := by
  intro a b c d e r x y z s t u i j l m n o p q
  simpa only [mapQuad,map_add,map_sum,map_smul] using
    congrArg f (hc a b c d e r x y z s t u i j l m n o p q)

end CatLib.FusionMultiplicity.PentagonCoordinates
