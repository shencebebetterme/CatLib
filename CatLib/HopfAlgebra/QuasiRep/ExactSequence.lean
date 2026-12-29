/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:21:53 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Multiplication
public import CatLib.HopfAlgebra.FiniteModuleRep.RestrictionExact
public import CatLib.TensorCategory.ExactSequence.Dimension

/-! # Exact sequences from finite quasi-Hopf algebra maps -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory Limits MonoidalCategory FiniteModuleRep
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

universe u
variable {k B C A : Type u} [Field k] [Ring B] [Ring C] [Ring A]
    [Algebra k B] [Algebra k C] [Algebra k A]
    {R : QuasiBialgebra k B} {T : QuasiBialgebra k C} {Q : QuasiBialgebra k A}
    (f : Q.Hom R) (g : T.Hom Q)
local notation "i" => restrict k f.toAlgHom
local notation "F" => restrict k g.toAlgHom

/-- A vector in a representation with scalar action gives a map out of the unit. -/
def unitVector (X : FiniteModuleRep k C) (h : ∀ c x, X.ρ c x = T.counit c • x)
    (x : X.V) : T.unit ⟶ X :=
  ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k X.V x),fun c y => by
    change (T.counit c * (show k from y)) • x = X.ρ c ((show k from y) • x)
    rw [h,mul_smul]⟩

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
    [IsAlgClosed k]
    (a : QuasiAntipode Q) (ha : Function.Bijective a.S)
    (b : QuasiAntipode R) (hb : Function.Bijective b.S)
    (c : QuasiAntipode T) (hc : Function.Bijective c.S)

omit [IsAlgClosed k] in
theorem scalar_trivial (X : FiniteModuleRep k C) (h : ∀ z x, X.ρ z x = T.counit z • x) :
    letI := c.finiteTensorCategory hc
    IsSumOfTensorUnits X := by
  let := c.finiteTensorCategory hc
  obtain ⟨Y,j,n,p,m,ep,lift⟩ := IsNormalTensorFunctor.exists_trace k (𝟙_ (FiniteModuleRep k C)) X
  have : Epi j := by
    constructor
    intro Z u v eq
    apply hom_ext
    apply ModuleCat.hom_ext
    ext x
    obtain ⟨r,hr⟩ := lift (unitVector X h x)
    have e : unitVector X h x ≫ u = unitVector X h x ≫ v := by
      rw [← hr,Category.assoc,eq,Category.assoc]
    have d := congrArg (fun t : T.unit ⟶ Z => t.hom.hom (1 : k)) e
    change u.hom.hom ((1 : k) • x) = v.hom.hom ((1 : k) • x) at d
    simpa using d
  exact IsSumOfTensorUnits.quotient k ⟨n,⟨Iso.refl _⟩⟩ (p ≫ j)

include a ha b hb c hc in
/-- Inflation followed by restriction is exact when the composite acts
through the counit and the dimensions multiply. -/
theorem exact_sequence (hf : Function.Surjective f.toAlgHom) (hg : Function.Injective g.toAlgHom)
    (h : ∀ z, f.toAlgHom (g.toAlgHom z) = algebraMap k B (T.counit z))
    (d : Module.finrank k A ≤ Module.finrank k B * Module.finrank k C) :
    letI := a.finiteTensorCategory ha
    letI := b.finiteTensorCategory hb
    letI := c.finiteTensorCategory hc
    TensorExactSequence (i) (F) := by
  let := a.finiteTensorCategory ha
  let := b.finiteTensorCategory hb
  let := c.finiteTensorCategory hc
  let := f.restrictMonoidal
  let := g.restrictMonoidal
  let := f.restrict_tensor
  let := g.restrict_tensor
  let := FiniteModuleRep.restrict_full k f.toAlgHom hf
  have dom := (DominantBySubobjects.iff_dominant k).mpr (restrict_dominant k g.toAlgHom hg)
  have t : ∀ X, tensorKernel (F) ((i).obj X) := by
    intro X
    apply scalar_trivial c hc
    intro z x
    change X.ρ (f.toAlgHom (g.toAlgHom z)) x = _
    rw [h,AlgHom.commutes]
    rfl
  obtain ⟨le,e⟩ := tensorSequence_dimension k dom t
  apply e.mpr
  apply le_antisymm _ le
  rw [a.globalFPDim_eq_finrank ha,b.globalFPDim_eq_finrank hb,c.globalFPDim_eq_finrank hc]
  exact_mod_cast d

end CatLib.QuasiBialgebra
