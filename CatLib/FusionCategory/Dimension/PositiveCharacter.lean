module

public import CatLib.LinearAlgebra.PositiveMatrix
public import CatLib.FusionRing.Table.Subrings
public import CatLib.FusionCategory.Center.DimensionQuotient
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # The positive character and dimension divisibility in arbitrary rank

The sum of all right fusion matrices has strictly positive entries. Left
multiplication preserves its positive eigenline by associativity. Normalizing
at the unit gives the Frobenius–Perron character on the simple basis.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix

namespace FusionTable
variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}

/-- The regular sum has positive coefficients between any two basis labels. -/
theorem Laws.regular_positive (h : t.Laws u d) (i j : Fin n) : ∃ b, 0 < t i b j := by
  by_contra! hh
  have zero (b) : t (d i) j b = 0 := by rw [← h.reciprocity i b j]; exact Nat.eq_zero_of_le_zero (hh b)
  have ax := h.assoc i (d i) j j
  simp [zero] at ax
  have atUnit := ax u
  simp [h.coeff_unit, h.leftUnit] at atUnit

/-- Every finite fusion table satisfying the based-ring laws has a positive
real dimension character. -/
theorem Laws.exists_dimensionCharacter (h : t.Laws u d) : ∃ v, t.DimensionCharacter v := by
  classical
  let : Nonempty (Fin n) := ⟨u⟩
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∑ b, (t i b j : ℝ)
  let L (a) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (t a i j : ℝ)
  have hS (i j) : 0 < S i j := by
    obtain ⟨b, hb⟩ := h.regular_positive i j
    change 0 < ∑ b, (t i b j : ℝ)
    exact Finset.sum_pos' (fun k _ => Nat.cast_nonneg _) ⟨b, Finset.mem_univ _, Nat.cast_pos.mpr hb⟩
  have comm (a) : L a * S = S * L a := by
    ext i j
    change ∑ k, (t a i k : ℝ) * (∑ b, (t k b j : ℝ)) = ∑ k, (∑ b, (t i b k : ℝ)) * (t a k j : ℝ)
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun k b => (t i b k : ℝ) * t a k j)]
    exact Finset.sum_congr rfl fun b _ => by exact_mod_cast h.assoc a i b j
  obtain ⟨r, v, _, pos, hv⟩ := PositiveMatrix.exists_positive_eigenvector S hS
  have stable (a) : S *ᵥ (L a *ᵥ v) = r • (L a *ᵥ v) := by
    rw [mulVec_mulVec, ← comm, ← mulVec_mulVec, hv, mulVec_smul]
  choose c hc using fun a => PositiveMatrix.eigenvector_proportional S hS pos hv (stable a)
  have val (a) : v a = c a * v u := by
    have e := hc a u
    change (∑ k, (t a u k : ℝ) * v k) = _ at e
    simpa [h.rightUnit] using e
  refine ⟨c, fun i => pos_of_mul_pos_left ((val i) ▸ pos i) (pos u).le, fun i j => ?_⟩
  apply mul_right_cancel₀ (pos u).ne'
  rw [mul_assoc, ← val, Finset.sum_mul]
  simp_rw [mul_assoc, ← val]
  exact (hc i j).symm

end FusionTable

open CategoryTheory CatLib FusionCenter

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every complex fusion category admits the positive dimension character
on its actual Grothendieck ring. -/
theorem exists_positive_grothendieck_character :
    ∃ χ : GrothendieckRing C →+* ℝ, ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep) := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨d, hd⟩ := (categoryTable_laws ℂ e).exists_dimensionCharacter
  obtain ⟨χ, hχ⟩ := ModularDimension.exists_character e d hd
  exact ⟨χ, fun i => by obtain ⟨j, rfl⟩ := e.surjective i; rw [hχ]; exact hd.positive j⟩

/-- ENO's global dimension quotient is integral for every spherical complex
fusion category, in any rank. -/
theorem spherical_global_dimension_quotient (p : PivotalStructure C) (hs : p.IsSpherical) :
    IsIntegral ℤ ((∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  obtain ⟨χ, hχ⟩ := exists_positive_grothendieck_character (C := C)
  exact spherical_dimension_quotient_isIntegral p hs χ hχ

end CatLib
