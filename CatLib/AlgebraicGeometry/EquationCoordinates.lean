/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:11:41 +08:00
-/
module

public import CatLib.AlgebraicGeometry.EquationIdeal

/-! # Scalar equations from an injective system of coordinates

Restriction to a separating collection of linear components preserves
the equation ideal itself. A basis of a finite-dimensional target then
supplies a specified finite list of scalar equations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.EquationIdeal
open PolyMap

variable {k V W U : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  {p : V → W} (hp : IsPolyMap k p)

/-- Separating linear coordinates preserve all polynomial consequences. -/
theorem of_injective (f : W →ₗ[k] U) (hf : Function.Injective f) :
    equationIdeal (f.isPolyMap.comp hp) = equationIdeal hp := by
  obtain ⟨g, left⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  unfold equationIdeal
  apply congrArg Ideal.span
  ext t
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨l.comp f,rfl⟩
  · rintro ⟨l,rfl⟩
    refine ⟨l.comp g, Subtype.ext (funext fun x => ?_)⟩
    change l ((g.comp f) (p x)) = l (p x)
    rw [left, LinearMap.id_apply]

/-- For a finite basis, the components in its dual basis suffice. -/
theorem coordinates {ι : Type*} [Fintype ι] (b : Module.Basis ι k W) :
    equationIdeal hp =
      Ideal.span (Set.range fun i => component hp (b.coord i)) := by
  apply le_antisymm
  · rw [equationIdeal, Ideal.span_le, Set.range_subset_iff]
    intro l
    have split : component hp l = ∑ i, component hp (b.coord i) * algebraMap k _ (l (b i)) := by
      apply Subtype.ext
      funext x
      change l (p x) = _
      have step (a : familyAlgebra k (id : V → V)) : Family.point k id x a = a.val x := rfl
      rw [← step,map_sum]
      simp only [map_mul,AlgHom.commutes]
      change l (p x) = ∑ i, (b.repr (p x)) i * l (b i)
      simpa only [map_sum, map_smul, smul_eq_mul]
        using (congrArg l (b.sum_repr (p x))).symm
    rw [split]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)
  · exact Ideal.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨b.coord i,rfl⟩)

end CatLib.Affine.EquationIdeal
