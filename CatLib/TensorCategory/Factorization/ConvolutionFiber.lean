/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:52:11 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.SchemeFiber
public import CatLib.TensorCategory.RelativeSequence.Ordinary.Cofree

/-! # Fiber functor on the dual at the subgroup convolution algebra -/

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

open ModuleInternalHom FiniteFiberFunctor WithConv
open scoped TensorProduct RingTheory.LinearMap
attribute [local instance] tensor
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "P" => fiber k H
local notation "L" => Vec.line (P)

open FiniteFactorization MonoidalOpposite
attribute [local instance] FiniteTensorCategory.reverseTensor

/-- Vec is the category of right modules over H* in Rep(H). -/
def convolutionPresentation :
    ModuleEquivalence (FiniteModuleRep k H) (P).Vec (RightModules (convolution k H).X) :=
  (linePresentation (P)).trans (TwoCategory.rightModulesEquivalence
    (uniqueAlgebra (lineHom (P) (L)) (cofreeLine k H)))

variable {B : Type (u+1)} [Category.{u} B] [FiniteTensorCategory k B]

/-- The dual at right modules over the image of H*, in bimodule order. -/
def FiberAtConvolution (j : FiniteModuleRep k H ⥤ B) [j.Monoidal] : Prop :=
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k
    (j.mapMon.obj (convolution k H)).X
  letI := Bimodule.linearModuleCategory k (j.mapMon.obj (convolution k H))
  ∃ (E : Type (u+1)) (_ : Category.{u} E) (_ : FiniteTensorCategory k E)
    (_ : DualModel k B (RightModules (j.mapMon.obj (convolution k H)).X) E),
    Nonempty (FiniteFiberFunctor k Eᴹᵒᵖ)

end CatLib.FiniteModuleRep.Standard

namespace CatLib.CoordinateCocycle
open CategoryTheory MonoidalCategory FiniteModuleRep FiniteFactorization
open QuasiBialgebra FiniteTensorCategory RelativeSequence MonoidalOpposite
open scoped TensorProduct
attribute [local instance] FiniteTensorCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4600
universe u
variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (ω : CoordinateCocycle k A) (f : A →ₐc[k] B) (g : A →ₐc[k] C)

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
variable [IsAlgClosed k]
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (e : Function.Bijective (productMap f g)) (t : ω.TrivialOn f) (v : ω.TrivialOn g)


include hf hg e t v in
theorem convolution_fiber :
    letI := ω.sheaves
    letI := (ω.inclusion g v).inflateMonoidal
    Standard.FiberAtConvolution k C (restrict k (ω.inclusion g v).toAlgHom) := by
  let := ω.sheaves
  let := Standard.tensor k B
  let := Standard.tensor k C
  let := (ω.inclusion f t).inflateMonoidal
  let := (ω.inclusion g v).inflateMonoidal
  let := (ω.inclusion f t).inflate_tensor
  let := (ω.inclusion g v).inflate_tensor
  let := FiniteModuleRep.restrict_full k (ω.inclusion f t).toAlgHom hf
  let := FiniteModuleRep.restrict_full k (ω.inclusion g v).toAlgHom hg
  have x : Exact (k:=k) (restrict k (ω.inclusion f t).toAlgHom)
      (restrict k (ω.inclusion g v).toAlgHom) := by
    obtain ⟨d,x,y⟩ := ω.exact f g hf hg e t v
    exact ⟨d,x,y⟩
  exact Exact.fiber_on_modules (Standard.fiber k C) (Standard.fiber k B) x
    (Standard.convolution k C) (Standard.convolutionPresentation k C)

include hf hg e in
/-- Basak–Gelaki, Corollary 5.11. Vanishing in cohomology suffices.
The output includes the change of representative and both trivializations. -/
theorem convolution_fiber_of_trivial_classes (h : ω.TrivialClassOn f) (s : ω.TrivialClassOn g) :
    ∃ η : CoordinateCocycle k A,
      (∃ L, Balanced L ∧ η.val = ω.val / boundary L) ∧ η.TrivialOn f ∧
      ∃ w : η.TrivialOn g,
        letI := η.sheaves
        letI := (η.inclusion g w).inflateMonoidal
        Standard.FiberAtConvolution k C (restrict k (η.inclusion g w).toAlgHom) := by
  obtain ⟨L,d,a,b⟩ := simultaneous f g ω h s e
  have u : (ω.adjust L d).TrivialOn f := congrArg Units.val a
  have w : (ω.adjust L d).TrivialOn g := congrArg Units.val b
  exact ⟨ω.adjust L d, ⟨L,d,rfl⟩,u,w,(ω.adjust L d).convolution_fiber f g hf hg e u w⟩

end CatLib.CoordinateCocycle
