/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:24:08 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.SchemeProjection
public import CatLib.HopfAlgebra.QuasiRep.SchemeKernel
public import CatLib.HopfAlgebra.QuasiRep.ExactSequence

/-! # Exact sequence of twisted coherent sheaves on a group scheme quotient -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open CategoryTheory FiniteModuleRep TensorProduct QuasiBialgebra QuasiBialgebra.Character WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 250000
universe u
variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (f : A →ₐc[k] B) (q : C →ₐc[k] A) (ω : CoordinateCocycle k C)

/-- Pullback of a regular cocycle by a group scheme homomorphism. -/
def inflate : CoordinateCocycle k A :=
  ofPoints (onTriples q.toAlgHom ω.val) (by
    intro R _ _ a b c d
    simp only [triples_apply,pull_mul]
    exact point_pentagon R ω.quasi rfl _ _ _ _) (by
    intro a b
    rw [triples_apply,subgroup_unit]
    exact point_unit ω.quasi rfl _ _)

def quotientHom : ω.quasi.Hom (inflate q ω).quasi where
  toAlgHom := q.toAlgHom
  counit := CoalgHomClass.counit_comp_apply q
  delta := CoalgHomClass.map_comp_comul_apply q
  associator := rfl

section
variable (ω : CoordinateCocycle k A) (f : A →ₐc[k] B)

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

end

theorem KernelFiber.point {R : Type u} [CommRing R] [Bialgebra k R] (h : KernelFiber f q)
    (a : WithConv (B →ₐ[k] R)) : pull q.toAlgHom (pull f.toAlgHom a) = 1 := by
  apply ofConv_injective
  ext x
  change a.ofConv (f (q x)) = _
  rw [h.composite,a.ofConv.commutes,AlgHom.convOne_apply]

theorem KernelFiber.trivial (h : KernelFiber f q) : (inflate q ω).TrivialOn f := by
  suffices t : onTriples f.toAlgHom (onTriples q.toAlgHom ω.val) = 1 from congrArg Units.val t
  apply Units.ext
  apply point₃
  intro a b c
  suffices t : pointValues (onTriples f.toAlgHom (onTriples q.toAlgHom ω.val)) a b c = 1 by
    rw [Units.val_one,map_one]
    exact congrArg Units.val t
  let : Bialgebra k (B ⊗[k] (B ⊗[k] B)) := TensorProduct.instBialgebra k k B (B ⊗[k] B)
  rw [triples_apply _ _ a b c,triples_apply _ _ (pull f.toAlgHom a) _ _,h.point f q b]
  exact point_unit ω.quasi rfl _ _

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] [IsAlgClosed k]

/-- Basak–Gelaki, Example 5.9. The inclusion and quotient are restriction
of scalars along the original two maps of coordinate rings. -/
theorem KernelFiber.sequence (h : KernelFiber f q)
    (hf : Function.Surjective f) (hq : Function.Injective q) :
    letI := ω.quasi.monoidalCategory
    TensorExactSequence (restrict k f.toAlgHom) (restrict k q.toAlgHom) :=
  exact_sequence ((inflate q ω).inclusion f (h.trivial f q ω)) (quotientHom q ω)
    (inflate q ω).quasiAntipode (inflate q ω).bijective (QuasiAntipode.ofHopfAlgebra k B)
    (QuasiAntipode.ofHopfAlgebra_bijective k B (finite_antipode_bijective k B))
    ω.quasiAntipode ω.bijective hf hq (h.composite f q) (h.dimension f q hq)

end CatLib.CoordinateCocycle
