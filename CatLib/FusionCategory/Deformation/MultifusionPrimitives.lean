/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:53:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.MultifusionOcneanu

/-! # Primitives of closed multifusion tensor cochains -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory Limits Words
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C]
local notation "L" => multifusionBoundaryLaws k C
local notation "K" => multifusionTensorComplex k C

/-- Every positive-degree categorical cocycle is the coboundary of an actual
natural transformation on the tensor product with one fewer factor. -/
theorem multifusion_exists_primitive (n : ℕ) (b : tensorTerm k C (n+1))
    (hb : tensorDifferential k C (L) (n+1) b = 0) :
    ∃ a : tensorTerm k C n, tensorDifferential k C (L) n a = b := by
  have h := ((K).exactAt_iff_isZero_homology (n+1)).mpr (ocneanu_multifusion k C (Nat.zero_lt_succ n))
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),ShortComplex.moduleCat_exact_iff] at h
  have hb' : ((K).d (n+1) ((n+1)+1)) b = 0 := by
    simp only [multifusionTensorComplex,tensorComplex,CochainComplex.of,CochainComplex.of_d]
    exact hb
  obtain ⟨a,ha⟩ := h b hb'
  refine ⟨a,?_⟩
  change ((K).d n (n+1)) a = b at ha
  simpa only [multifusionTensorComplex,tensorComplex,CochainComplex.of,CochainComplex.of_d] using ha

/-- The same assertion with the face formula evaluated on tuples of duals. -/
theorem multifusion_exists_primitive_coordinates (n : ℕ) (b : tensorTerm k C (n+1))
    (hb : tensorBoundary (n+1) (tensorCoordinates k C (n+1) b).val = 0) :
    ∃ a : tensorTerm k C n, tensorBoundary n (tensorCoordinates k C n a).val =
      (tensorCoordinates k C (n+1) b).val := by
  obtain ⟨a,ha⟩ := multifusion_exists_primitive k C n b (by
    apply (tensorCoordinates k C (n+2)).injective
    apply Subtype.ext
    rw [map_zero]
    exact (tensorDifferential_apply k C (L) (n+1) b).trans hb)
  exact ⟨a,by rw [← tensorDifferential_apply k C (L) n,ha]⟩

end CatLib.InternalHochschild
