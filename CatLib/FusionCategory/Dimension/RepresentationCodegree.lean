/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:44:09 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Center.TransferSchurElement
public import CatLib.FusionCategory.Center.TransferIrreducibles
public import CatLib.FusionRing.RepresentationIntegrality

/-! # Formal codegrees of arbitrary irreducible fusion-ring representations

The usual trace formula for the codegree agrees with the global dimension
divided by the dimension of the corresponding simple central constituent.
This identifies the scalar action of the Schur element and proves the
Galois-invariant principal-ideal condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits FusionCenter
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false

section

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory ℂ C] [Fintype (SimpleClass C)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The trace-defined formal codegree. The numerator is the dual pairing
of the character with itself, and the denominator is the dimension of the
representation. -/
def representationCodegree (ρ : GrothendieckRing C →+* Module.End ℂ V) : ℂ :=
  (∑ i : SimpleClass C, LinearMap.trace ℂ V (ρ (GrothendieckRing.of (fusionDualClass ℂ i).rep)) *
    LinearMap.trace ℂ V (ρ (GrothendieckRing.of i.rep))) / (Module.finrank ℂ V : ℂ)

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem schur_data [Nontrivial V] (p : PivotalStructure C) (hs : p.IsSpherical)
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    ∃ Z : Center C, Simple Z ∧ (∃ f : Z.1 ⟶ 𝟙_ C, f ≠ 0) ∧
      representationCodegree ρ = centralSchurValue p Z ∧
      ∑ i : SimpleClass C, LinearMap.trace ℂ V (ρ (GrothendieckRing.of (fusionDualClass ℂ i).rep)) •
        ρ (GrothendieckRing.of i.rep) = representationCodegree ρ • (1 : Module.End ℂ V) := by
  classical
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  obtain ⟨Z,sz,e,intertwine⟩ := irreducible_equiv_transfer p ρ irr
  let := sz
  obtain ⟨w,nw⟩ := exists_ne (0 : V)
  let s : Z ⟶ U := e.symm w
  have ns : s ≠ 0 := fun h => nw (by simpa [s] using congrArg e h)
  obtain ⟨t,st⟩ := simple_map_retract (IsMultifusionCategory.semisimple (k := ℂ) U) ns
  let A := adjointHomLinearEquiv ℂ (inductionAdjunction (C := C) ℂ).2 Z (𝟙_ C)
  refine ⟨Z, sz, ⟨A s,fun h => ns (A.map_eq_zero_iff.mp h)⟩, ?_⟩
  have char (X : C) : multiplicityTrace Z (transferEnd ℂ p X) = LinearMap.trace ℂ V (ρ (GrothendieckRing.of X)) := by
    let M := Linear.rightComp ℂ Z (transferEnd ℂ p X)
    have sim : e.conj M = ρ (GrothendieckRing.of X) := by
      apply LinearMap.ext
      intro v
      obtain ⟨a,rfl⟩ := e.surjective v
      change e (M (e.symm (e a))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact intertwine X a
    change LinearMap.trace ℂ _ M = _
    rw [←sim,LinearMap.trace_conj']
  have op : ∑ i : SimpleClass C, LinearMap.trace ℂ V (ρ (GrothendieckRing.of (fusionDualClass ℂ i).rep)) •
      ρ (GrothendieckRing.of i.rep) = centralSchurValue p Z • (1 : Module.End ℂ V) := by
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := e.surjective v
    have h := congrArg e (transferSchur_action p hs Z s t st a)
    simpa only [transferSchurElement,Preadditive.comp_sum,Linear.comp_smul,map_sum,map_smul,
      intertwine,char,LinearMap.sum_apply,LinearMap.smul_apply,Module.End.one_apply] using h
  have traced := congrArg (LinearMap.trace ℂ V) op
  simp only [map_sum,map_smul,smul_eq_mul,LinearMap.trace_one] at traced
  have dim : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have value : representationCodegree ρ = centralSchurValue p Z := (div_eq_iff dim).mpr traced
  exact ⟨value,value ▸ op⟩

/-- The character-weighted sum of the simple matrices acts by the formal
codegree on every vector. -/
theorem representationSchur_eq_codegree_smul [Nontrivial V] (p : PivotalStructure C) (hs : p.IsSpherical)
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    ∑ i : SimpleClass C, LinearMap.trace ℂ V (ρ (GrothendieckRing.of (fusionDualClass ℂ i).rep)) •
      ρ (GrothendieckRing.of i.rep) = representationCodegree ρ • (1 : Module.End ℂ V) := by
  obtain ⟨_,_,_,_,op⟩ := schur_data p hs ρ irr
  exact op

/-- Every irreducible formal codegree is realized by the global dimension
divided by the underlying pivotal dimension of a simple in the induced unit. -/
theorem exists_representationCodegree_constituent [Nontrivial V] (p : PivotalStructure C) (hs : p.IsSpherical)
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    ∃ Z : Center C, Simple Z ∧ (∃ f : Z.1 ⟶ 𝟙_ C, f ≠ 0) ∧ representationCodegree ρ = centralSchurValue p Z := by
  obtain ⟨Z,s,f,h,_⟩ := schur_data p hs ρ irr
  exact ⟨Z,s,f,h⟩

/-- The global dimension divided by any irreducible formal codegree is
the dimension of an actual object, the restriction of its central constituent. -/
theorem spherical_representationCodegree_quotient_dimension [Nontrivial V]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    ∃ X : C, (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / representationCodegree ρ =
      pivotalDimension ℂ p X := by
  obtain ⟨Z,_,_,val⟩ := exists_representationCodegree_constituent p hs ρ irr
  refine ⟨Z.1,?_⟩
  rw [val,centralSchurValue,div_div_eq_mul_div,mul_div_cancel_left₀ _ (sphericalGlobalDimension_ne_zero p hs)]

/-- Ostrik's Galois-invariant ideal criterion for every irreducible complex
representation of the Grothendieck ring of a spherical fusion category. -/
theorem spherical_representationCodegree_isDNumber [Nontrivial V] (p : PivotalStructure C) (hs : p.IsSpherical)
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    IsDNumber (representationCodegree ρ) := by
  let := Module.Finite.of_basis (simpleBasis (C := C) ℂ)
  obtain ⟨Z,s,⟨f,nf⟩,val,op⟩ := schur_data p hs ρ irr
  let := s
  have ints (a : GrothendieckRing C) : IsIntegral ℤ (LinearMap.trace ℂ V (ρ a)) :=
    integral_trace_of_integral_endomorphism ((IsIntegral.of_finite ℤ a).map ρ.toIntAlgHom)
  have integral := integral_weighted_representation ρ
    (fun i : SimpleClass C => LinearMap.trace ℂ V (ρ (GrothendieckRing.of (fusionDualClass ℂ i).rep)))
    (fun i => ints _) (fun i => GrothendieckRing.of i.rep)
  rw [op] at integral
  obtain ⟨v,nv⟩ := exists_ne (0 : V)
  have hi : IsIntegral ℤ (representationCodegree ρ) := integral_of_eigenvalue_of_integral_endomorphism integral
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (by simp), nv⟩)
  apply (isDNumber_iff_integral_ratios hi).mpr
  intro σ
  rw [val]
  exact centralSchurValue_integral_ratios p hs Z nf σ.toRingEquiv

end CatLib.InducedUnit
