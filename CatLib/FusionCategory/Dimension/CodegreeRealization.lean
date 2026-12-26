/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:43:33 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.MultifusionCodegree
public import CatLib.FusionCategory.Sphericalization.CyclotomicTransfer
public import CatLib.FusionRing.BasisEmbedding
public import CatLib.FusionRing.Codegree.SchurScalar

/-! # A complex realization for the diagonal codegree

A number-field form of the diagonal fusion category realizes its integral
Grothendieck ring over the complex numbers. Preserving the simple basis
also preserves duality and hence every complex formal codegree.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GrothendieckRing InducedUnit BlockMorita
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
attribute [local instance] Abelian.hasFiniteBiproducts blockFusion
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category.{0} C] {V : Type*} [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

/-- The fusion case over any characteristic-zero algebraically closed
base with complex coefficients. -/
theorem FusionCategory.complexCodegree_isDNumber [FusionCategory k C] [Fintype (SimpleClass C)]
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    IsDNumber (Codegree.formal (multifusionBasis k C) ρ) := by
  obtain ⟨D,cat,fus,f,g,eq⟩ := FusionCategory.exists_complex_grothendieck k C
  let := Fintype.ofEquiv _ g
  let σ := ρ.comp f.symm.toRingHom
  have onBasis (i : SimpleClass C) :
      f.toRingHom ((multifusionBasis k C).basis i) = (multifusionBasis ℂ D).basis (g i) := by
    rw [multifusionBasis_apply, multifusionBasis_apply]
    exact eq i
  have dual (i : SimpleClass C) : g (fusionDualClass k i) = fusionDualClass ℂ (g i) := by
    simpa only [multifusionBasis_dual, Equiv.toEmbedding_apply] using
      BasedRingData.dual_embedding (multifusionBasis k C) (multifusionBasis ℂ D)
        f.toRingHom g.toEmbedding onBasis i
  have image (i : SimpleClass C) : σ (of (g i).rep) = ρ (of i.rep) := by
    rw [← eq]
    exact congrArg ρ (f.symm_apply_apply _)
  have irr' : IsIrreducibleFusionRepresentation σ := by
    intro W h
    apply irr W
    intro i v hv
    rw [← image]
    exact h _ v hv
  have e : Codegree.formal (multifusionBasis k C) ρ = representationCodegree σ := by
    simp only [Codegree.formal, multifusionBasis_apply, multifusionBasis_dual, representationCodegree]
    rw [← g.sum_comp]
    simp only [← dual, image]
  rw [e]
  exact representationCodegree_isDNumber σ irr'

/-- A nonzero unit summand reduces an arbitrary multifusion category to
the preceding fusion category. -/
theorem MultifusionCategory.complexCodegree_isDNumber [MultifusionCategory k C]
    [Fintype (SimpleClass C)]
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    IsDNumber (Codegree.formal (multifusionBasis k C) ρ) := by
  obtain ⟨X,s,u,h⟩ := exists_nonzero_unit_summand k ρ
  let : FusionCategory k (Block u u) := blockFusion k u
  let := SimpleClass.fintype k (Block u u)
  let := CornerRepresentation.nontrivial_range (ρ (of X)) h
  rw [← diagonalRepresentation_codegree k u ρ irr h]
  exact FusionCategory.complexCodegree_isDNumber k _
    (diagonalRepresentation_irreducible k u ρ irr)

section Coefficients
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [MultifusionCategory k C] [Fintype (SimpleClass C)]
  {L W : Type*} [Field L] [IsAlgClosed L] [CharZero L] [AddCommGroup W]
  [Module L W] [Nontrivial W]

/-- The formal codegree using the right-dual labels and the original
simple objects. The coefficient field may differ from the base field. -/
def MultifusionCategory.formalCodegree (ρ : GrothendieckRing C →+* Module.End L W) : L :=
  (∑ i : SimpleClass C, LinearMap.trace L W (ρ (of (fusionDualClass k i).rep)) *
    LinearMap.trace L W (ρ (of i.rep))) / (Module.finrank L W : L)

/-- The scalar in the original Schur-element definition agrees with
the trace formula on the given simple module. -/
theorem MultifusionCategory.formalCodegree_action
    (ρ : GrothendieckRing C →+* Module.End L W)
    (irr : ∀ U : Submodule L W, (∀ i : SimpleClass C, ∀ w ∈ U, ρ (of i.rep) w ∈ U) →
      U = ⊥ ∨ U = ⊤) :
    ∑ i : SimpleClass C, LinearMap.trace L W (ρ (of (fusionDualClass k i).rep)) • ρ (of i.rep) =
      MultifusionCategory.formalCodegree k ρ • 1 := by
  have h := Codegree.schur_action_over (multifusionBasis k C) ρ
    (by simpa only [multifusionBasis_apply] using irr)
  simpa only [Codegree.formalOver, multifusionBasis_apply, multifusionBasis_dual,
    MultifusionCategory.formalCodegree] using h

end Coefficients

section
variable [MultifusionCategory k C] [Fintype (SimpleClass C)]
  {L W : Type*} [Field L] [IsAlgClosed L] [CharZero L] [AddCommGroup W]
  [Module L W] [Nontrivial W]

/-- Ostrik, Theorem 1.2. The ideal of the formal codegree in the ring of
algebraic integers is Galois-stable. No simple-unit assumption is used. -/
theorem MultifusionCategory.formalCodegree_isDNumber
    (ρ : GrothendieckRing C →+* Module.End L W)
    (irr : ∀ U : Submodule L W, (∀ i : SimpleClass C, ∀ w ∈ U, ρ (of i.rep) w ∈ U) →
      U = ⊥ ∨ U = ⊤) :
    IsDNumberIn (MultifusionCategory.formalCodegree k ρ) := by
  have := Codegree.finite_of_simple (multifusionBasis k C) ρ
    (by simpa only [multifusionBasis_apply] using irr)
  have e : MultifusionCategory.formalCodegree k ρ = Codegree.formalOver (multifusionBasis k C) ρ := by
    simp only [MultifusionCategory.formalCodegree, Codegree.formalOver,
      multifusionBasis_apply, multifusionBasis_dual]
  rw [e]
  refine Codegree.formalOver_isDNumberIn _ ?_ ρ ?_
  · intro n _ σ h
    simp only [multifusionBasis_apply] at h
    exact MultifusionCategory.complexCodegree_isDNumber k σ h
  · simpa only [multifusionBasis_apply] using irr

end
end CatLib
