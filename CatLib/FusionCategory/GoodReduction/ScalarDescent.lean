/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:59:12 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.SmallPentagon
public import CatLib.FusionCategory.GoodReduction.ResidueGauge
public import CatLib.AlgebraicGeometry.TangentDescent

/-! # Descent of the normalized lifting criteria to a split ground field

The special fiber can be tested after extending the ground field. In
degree four the equations for a primitive are linear. In degree three
the tangent lifting property of the orbit morphism descends directly.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity
open CatLib.Affine
set_option maxHeartbeats 850000

variable {I M k K : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [Field k] [Field K] [Algebra k K]

namespace PentagonCoordinates

omit [DecidableEq I] [DecidableEq M] [Algebra k K] in
theorem Closed.extend {A : Triple I M k} {P : Quad I M k} (h : Closed A P) (i : k →+* K) :
    Closed (mapTriple i A) (mapQuad i P) := by
  intro a b c d e f x y z s t u v j r l m n o p
  simpa only [mapTriple,mapQuad,smul_eq_mul,map_sum,map_mul,map_add] using
    congrArg i (h a b c d e f x y z s t u v j r l m n o p)

private theorem retract_mul_right (φ : K →ₗ[k] k) (b : K) (a : k) :
    φ (b * algebraMap k K a) = φ b * a := by
  rw [mul_comm,retract_mul,mul_comm]

omit [DecidableEq I] [DecidableEq M] in
theorem differential_retract (φ : K →ₗ[k] k) (A : Triple I M k) (B : Triple I M K) :
    differential A (mapTriple φ B) =
    mapQuad φ (differential (mapTriple (algebraMap k K) A) B) := by
  funext a b c d e x y s t i j r l m n
  simp only [mapTriple,mapQuad,differential,Pi.add_apply,Pi.sub_apply,long,short,
    map_sum,map_add,map_sub,← map_mul,retract_mul,retract_mul_right]

theorem Exact.descend {A : Triple I M k} (h : Exact N (mapTriple (algebraMap k K) A)) :
    Exact N A := by
  intro P hP hc hn
  let i := algebraMap k K
  have hs : Supported N (mapQuad i P) := by
    intro a b c d e x y s t l m n o p q h
    apply hP a b c d e x y s t l m n o p q
    intro hz
    exact h (by simp [mapQuad,hz])
  obtain ⟨B,hB,h₀,hδ⟩ := h hs (hc.extend i) (by
    intro a b c d e x y s t l m n o p q hu
    simp [mapQuad,hn a b c d e x y s t l m n o p q hu])
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  refine ⟨mapTriple φ B,?_,?_,?_⟩
  · intro a b c d p q hh
    apply hB a b c d p q
    intro hz
    exact hh (by simp [mapTriple,hz])
  · intro a b c d p q hu
    simp [mapTriple,h₀ a b c d p q hu]
  · rw [differential_retract,hδ]
    funext a b c d e x y s t l m n o p q
    exact retract_scalar hφ _

end PentagonCoordinates

namespace Rules.Recoupling

/-- A solution of the linearized gauge problem over any field extension
implies one over the ground field. -/
theorem InfinitesimallyRigid.descend {A : N.Recoupling k}
    (h : (A.map (algebraMap k K)).InfinitesimallyRigid) : A.InfinitesimallyRigid := by
  exact A.infinitesimallyRigid_iff.mpr (A.liftsResidueTangents h).descend

end Rules.Recoupling
end CatLib.FusionMultiplicity
