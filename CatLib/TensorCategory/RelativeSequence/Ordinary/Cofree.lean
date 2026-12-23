/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:50:49 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.Double
public import CatLib.TensorCategory.RelativeSequence.Ordinary.LineAlgebra
public import CatLib.TensorCategory.Module.FiberDual.CofreeLine

/-! # Presentation of the quotient module by the kernel convolution algebra -/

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
attribute [local instance] tensor

/-- The action through F is equivalent to right modules over the image
of H* with its convolution product and right translation action. -/
def PresentsQuotient (i : FiniteModuleRep k H ⥤ B) [i.Monoidal] (F : B ⥤ C) [F.Monoidal] : Prop :=
  letI := RestrictAction.action F C
  Nonempty (ModuleEquivalence B C (RightModules (i.mapMon.obj (convolution k H)).X))

variable {i : FiniteModuleRep k H ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)

theorem presents (e : letI := s.fiberMonoidal k
    MonoidallyIsomorphic (forget k H) (TensorExactSequence.fiber k (i:=i) (F:=F))) :
    PresentsQuotient k H i F := by
  let := s.fiberMonoidal k
  let U : FiberFunctor k (FiniteModuleRep k H) := ⟨forget k H,isFiberFunctor k H⟩
  have h : MonoidallyIsomorphic (fiber k H).toFiber.F (forget k H) := U.toFinite_toFiber
  exact Ordinary.modules_of_iso k s (fiber k H) (h.trans e) (cofreeLine k H)

end CatLib.FiniteModuleRep.Standard

namespace CatLib.QuantumDouble
open Coalgebra HopfAlgebra WithConv CategoryTheory FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4600

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
attribute [local instance] dualCopHopfAlgebra
attribute [local instance] Standard.tensor Standard.finDual
variable [IsCocomm k H] [IsAlgClosed k]

local notation "I₀" => restrict k (retraction k H).toAlgHom
local notation "F₀" => restrict k (dualInclusion k H).toAlgHom

/-- Example 5.8. The algebra H* is inflated along the retraction of D(H). -/
theorem double_presentation :
    letI := restrictMonoidal k (retraction k H)
    letI := restrictMonoidal k (dualInclusion k H)
    Standard.PresentsQuotient k H (I₀) (F₀) := by
  let := restrictMonoidal k (retraction k H)
  let := restrictMonoidal k (dualInclusion k H)
  let := Standard.tensor_restrict (retraction k H)
  let := Standard.tensor_restrict (dualInclusion k H)
  have s := double_sequence k H
  exact Standard.presents k H s (Standard.standard_iso (retraction k H) (dualInclusion k H)
    (retraction_dual k H) s)

end CatLib.QuantumDouble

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

theorem cofree_modules (hf : Function.Surjective f.toAlgHom) (hg : Function.Injective g.toAlgHom)
    (h : ∀ z, f.toAlgHom (g.toAlgHom z) = algebraMap k B (T.counit z))
    (d : Module.finrank k A ≤ Module.finrank k B * Module.finrank k C) :
    letI := a.finiteTensorCategory ha
    letI := c.finiteTensorCategory hc
    letI := g.restrictMonoidal
    letI := f.inflateMonoidal
    Standard.PresentsQuotient k B (i) (F) := by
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
  apply Standard.presents k B s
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

/-- The quotient module in Example 5.9 is the category of right modules
over the image of the convolution algebra k[H]. -/
theorem KernelFiber.presentation (h : KernelFiber f q) (hf : Function.Surjective f)
    (hq : Function.Injective q) :
    letI := (inflate q ω).sheaves
    letI := ω.sheaves
    letI := (quotientHom q ω).restrictMonoidal
    letI := ((inflate q ω).inclusion f (h.trivial f q ω)).inflateMonoidal
    Standard.PresentsQuotient k B
      (restrict k ((inflate q ω).inclusion f (h.trivial f q ω)).toAlgHom)
      (restrict k (quotientHom q ω).toAlgHom) :=
  cofree_modules ((inflate q ω).inclusion f (h.trivial f q ω)) (quotientHom q ω)
    (inflate q ω).quasiAntipode (inflate q ω).bijective ω.quasiAntipode ω.bijective
    hf hq (h.composite f q) (h.dimension f q hq)

end CatLib.CoordinateCocycle
