/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:24:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralCharacter
public import CatLib.FusionCategory.Frobenius.AdjointTrace
public import CatLib.RepresentationTheory.UnipotentInvariants

/-! # Extending an integral character from a normal subgroup

An irreducible restriction spans the endomorphism algebra. Its integral
operator span is finitely generated and stable under conjugation by the
whole group. Integral determinants then recover the scalar part.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)

theorem full_operator_span (irr : ρ.IsIrreducible) :
    Submodule.span ℂ (Set.range ρ) = ⊤ := by
  apply top_unique
  intro X hx
  clear hx
  obtain ⟨a,rfl⟩ := RepresentationTheory.asAlgebraHom_surjective_of_irreducible ρ X
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single g c =>
    rw [Representation.asAlgebraHom_single]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self _))

theorem integral_of_normal (N : Subgroup G) [N.Normal] [Group.FG N]
    (irr : Representation.IsIrreducible (ρ.comp N.subtype))
    (det : ∀ g, IsIntegral ℤ (LinearMap.det (ρ g)))
    (ic : IntegralCharacter (ρ.comp N.subtype)) : IntegralCharacter ρ := by
  let L := Submodule.span ℤ (Set.range (ρ.comp N.subtype))
  have fg : L.FG := fg_complex_operators _ ic
  have full : Submodule.span ℂ (L : Set (End ℂ V)) = ⊤ := by
    apply top_unique
    rw [← full_operator_span _ irr]
    exact Submodule.span_mono Submodule.subset_span
  have stable (g : G) : ∀ X ∈ L, (blockEquiv ρ g).conj.toLinearMap X ∈ L := by
    change L ≤ L.comap ((blockEquiv ρ g).conj.toLinearMap.restrictScalars ℤ)
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change (blockEquiv ρ g).conj (ρ x.val) ∈ L
    apply Submodule.subset_span
    let y : N := ⟨g*x.val*g⁻¹,Subgroup.Normal.conj_mem (inferInstance : N.Normal) x.val x.property g⟩
    refine ⟨y,?_⟩
    change ρ (g*x.val*g⁻¹) = ρ g * (ρ x.val * ρ g⁻¹)
    rw [map_mul,map_mul,mul_assoc]
  intro g
  apply integral_of_conjugation ρ g (det g)
  intro m _
  simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues
    (blockEquiv ρ (g^m)).conj.toLinearMap
    (fun _ => integral_of_stable_span L fg full (stable _)) 1

end CatLib.Frobenius.Constituent
