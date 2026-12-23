/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:09:19 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Simultaneous
public import CatLib.HopfAlgebra.QuasiRep.Multiplication
public import CatLib.HopfAlgebra.QuasiRep.TrivialFiber
public import CatLib.TensorCategory.Factorization.FiberModules

/-! # Fiber functors from factorizations of finite group schemes

Basak–Gelaki, Corollary 5.11, starting with vanishing
of the two restricted cohomology classes. We work on the coordinate algebras throughout.
-/

@[expose] public section
noncomputable section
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

/-- The three-cocycle is identically one after restriction. -/
def TrivialOn : Prop :=
  Algebra.TensorProduct.map f.toAlgHom (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom)
    ω.val.val = 1

/-- With literally trivial restriction, pushforward of coherent sheaves
along the closed subgroup preserves the tensor product strictly on fibers. -/
def inclusion (t : ω.TrivialOn f) : ω.quasi.Hom (ofBialgebra k B) where
  toAlgHom := f.toAlgHom
  counit := fun x => CoalgHomClass.counit_comp_apply f x
  delta := fun x => CoalgHomClass.map_comp_comul_apply f x
  associator := t

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]

/-- Twisted coherent sheaves on the finite group scheme. -/
abbrev sheaves : FiniteTensorCategory k (FiniteModuleRep k A) :=
  ω.quasiAntipode.finiteTensorCategory ω.bijective

variable (k B) in
abbrev plain : FiniteTensorCategory k (FiniteModuleRep k B) :=
  (QuasiAntipode.ofHopfAlgebra k B).finiteTensorCategory
    (QuasiAntipode.ofHopfAlgebra_bijective k B (finite_antipode_bijective k B))

variable [IsAlgClosed k]
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (e : Function.Bijective (productMap f g)) (t : ω.TrivialOn f) (v : ω.TrivialOn g)

include hf hg e t v in
/-- The ordered tensor product in Coh(G,ω) realizes the given
factorization G = G₁G₂. -/
theorem exact :
    letI := ω.sheaves
    letI := plain k B
    letI := plain k C
    letI := (ω.inclusion f t).restrictMonoidal
    letI := (ω.inclusion g v).restrictMonoidal
    letI := (ω.inclusion f t).restrict_tensor
    letI := (ω.inclusion g v).restrict_tensor
    Exact (k:=k) (restrict k (ω.inclusion f t).toAlgHom) (restrict k (ω.inclusion g v).toAlgHom) :=
  exact_of_pair (ω.inclusion f t) (ω.inclusion g v) ω.quasiAntipode ω.bijective
    (QuasiAntipode.ofHopfAlgebra k B)
    (QuasiAntipode.ofHopfAlgebra_bijective k B (finite_antipode_bijective k B))
    (QuasiAntipode.ofHopfAlgebra k C)
    (QuasiAntipode.ofHopfAlgebra_bijective k C (finite_antipode_bijective k C)) hf hg e

set_option quotPrecheck false
local notation "J" => restrict k (ω.inclusion g v).toAlgHom
local notation "P" => (ofBialgebra k B).standardFiber rfl
local notation "R" => (ofBialgebra k C).standardFiber rfl

include hf hg e t v in
/-- The Morita dual at modules over the image of the internal end of
the line carries a fiber functor. The tensor reverse accounts for the
composition convention for module endofunctors. -/
theorem standard_fiber :
    letI := ω.sheaves
    letI := plain k C
    letI := (ω.inclusion g v).restrictMonoidal
    FiberAtLine (R) (J) := by
  let := ω.sheaves
  let := plain k B
  let := plain k C
  let := (ω.inclusion f t).restrictMonoidal
  let := (ω.inclusion g v).restrictMonoidal
  let := (ω.inclusion f t).restrict_tensor
  let := (ω.inclusion g v).restrict_tensor
  let := (ω.inclusion f t).restrict_full hf
  let := (ω.inclusion g v).restrict_full hg
  exact Exact.fiber_at_line (R) (P) (ω.exact f g hf hg e t v)

include hf hg e in
/-- Basak–Gelaki, Corollary 5.11. Vanishing in cohomology suffices.
The output includes the change of representative and both trivializations. -/
theorem fiber_of_trivial_classes (h : ω.TrivialClassOn f) (s : ω.TrivialClassOn g) :
    ∃ η : CoordinateCocycle k A,
      (∃ L, Balanced L ∧ η.val = ω.val / boundary L) ∧ η.TrivialOn f ∧
      ∃ w : η.TrivialOn g,
        letI := η.sheaves
        letI := plain k C
        letI := (η.inclusion g w).restrictMonoidal
        FiberAtLine (R) (restrict k (η.inclusion g w).toAlgHom) := by
  obtain ⟨L,d,a,b⟩ := simultaneous f g ω h s e
  have u : (ω.adjust L d).TrivialOn f := congrArg Units.val a
  have w : (ω.adjust L d).TrivialOn g := congrArg Units.val b
  exact ⟨ω.adjust L d, ⟨L,d,rfl⟩,u,w,(ω.adjust L d).standard_fiber f g hf hg e u w⟩

end CatLib.CoordinateCocycle
