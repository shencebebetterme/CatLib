/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:31:50 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.StandardReverse
public import CatLib.HopfAlgebra.QuasiRep.SequenceFiber
public import CatLib.HopfAlgebra.QuasiRep.SchemeSequence

/-! # Factorization of the dual of a quasi-Hopf quotient -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.Standard
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u

open MonoidalOpposite MatrixCoefficient TensorExactSequence
variable (k H : Type u) [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {B C : Type (u+1)} [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C]
attribute [local instance] FiniteTensorCategory.reverseTensor QuantumDouble.dualHopfAlgebra
  finDual tensor repTensor
open FiniteFactorization
local notation "A" => FiniteModuleRep k (WithConv (Module.Dual k H))

/-- Factorization of the tensor reverse of the dual at the quotient, by
representations of the convolution dual and the original quotient. -/
def DualProduct (F : B ⥤ C) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] : Prop :=
    letI := RestrictAction.action F C
    letI := RestrictAction.linearOfTensorFunctor F C k
    ∃ (L : Type (u+1)) (_ : Category.{u} L) (_ : FiniteTensorCategory k L)
      (_ : DualModel k B C L)
      (r : (A) ⥤ Lᴹᵒᵖ) (_ : r.Monoidal) (_ : r.Additive) (_ : IsTensorFunctor k r) (_ : r.Full)
      (p : C ⥤ Lᴹᵒᵖ) (_ : p.Monoidal) (_ : p.Additive)
      (_ : IsTensorFunctor k p) (_ : p.Full),
      Exact (k := k) r p

end CatLib.FiniteModuleRep.Standard

namespace CatLib.QuasiBialgebra
open CategoryTheory Limits MonoidalCategory FiniteModuleRep
attribute [local instance] Abelian.hasFiniteBiproducts Standard.tensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4600
universe u
variable {k B C A : Type u} [Field k] [Ring B] [Ring C] [Ring A]
    [HopfAlgebra k B] [Algebra k C] [Algebra k A]
    {T : QuasiBialgebra k C} {Q : QuasiBialgebra k A}
    (f : Q.Hom (ofBialgebra k B)) (g : T.Hom Q)
local notation "i" => restrict k f.toAlgHom
local notation "F" => restrict k g.toAlgHom

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] [IsAlgClosed k]
    (a : QuasiAntipode Q) (ha : Function.Bijective a.S)
    (c : QuasiAntipode T) (hc : Function.Bijective c.S)

theorem dual_product (hf : Function.Surjective f.toAlgHom) (hg : Function.Injective g.toAlgHom)
    (h : ∀ z, f.toAlgHom (g.toAlgHom z) = algebraMap k B (T.counit z))
    (d : Module.finrank k A ≤ Module.finrank k B * Module.finrank k C) :
    letI := a.finiteTensorCategory ha
    letI := c.finiteTensorCategory hc
    letI := g.restrictMonoidal
    letI := g.restrict_tensor
    Standard.DualProduct k B (F) := by
  let := a.finiteTensorCategory ha
  let := c.finiteTensorCategory hc
  let := f.inflateMonoidal
  let := g.restrictMonoidal
  let := f.inflate_tensor
  let := g.restrict_tensor
  have s : TensorExactSequence (i) (F) :=
    exact_sequence f g a ha (QuasiAntipode.ofHopfAlgebra k B)
      (QuasiAntipode.ofHopfAlgebra_bijective k B (finite_antipode_bijective k B))
      c hc hf hg h d
  apply Standard.ordinary_reversed k B s
  exact ⟨kernelIso f g c hc h,kernelMonoidal f g c hc h⟩

end CatLib.QuasiBialgebra

namespace CatLib.CoordinateCocycle
open CategoryTheory FiniteModuleRep QuasiBialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
universe u
variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (f : A →ₐc[k] B) (q : C →ₐc[k] A) (ω : CoordinateCocycle k C)
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] [IsAlgClosed k]

/-- Basak–Gelaki, Example 5.9, in the quotient module presentation.
The quotient category has the given associator, the middle category its inflation. -/
theorem KernelFiber.factorization (h : KernelFiber f q) (hf : Function.Surjective f)
    (hq : Function.Injective q) :
    letI := (inflate q ω).sheaves
    letI := ω.sheaves
    letI := (quotientHom q ω).restrictMonoidal
    letI := (quotientHom q ω).restrict_tensor
    Standard.DualProduct k B (restrict k (quotientHom q ω).toAlgHom) :=
  dual_product ((inflate q ω).inclusion f (h.trivial f q ω)) (quotientHom q ω)
    (inflate q ω).quasiAntipode (inflate q ω).bijective ω.quasiAntipode ω.bijective
    hf hq (h.composite f q) (h.dimension f q hq)

end CatLib.CoordinateCocycle
