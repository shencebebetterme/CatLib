/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:38:22 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.GrothendieckRing
public import CatLib.FusionRing.BasisEmbedding

/-! # The simple basis of a marked semisimple multitensor category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [SemisimpleMultitensorCategory k C]
local notation "ss" => SemisimpleMultitensorCategory.semisimple (k := k) (C := C)
local notation "S" => GrothendieckRing.semisimpleBasedRingData k ss

/-- The category realizes its own based Grothendieck ring with its canonical simple labels. -/
def GrothendieckRing.semisimpleCategorification : Categorification S k C where
  ringEquiv := RingEquiv.refl _
  indices := Equiv.refl _
  on_basis := GrothendieckRing.compositionBasis_apply k

namespace Categorification
variable {ι R : Type*} [Ring R] {B : BasedRingData ι R} (Q : Categorification B k C)

omit [IsAlgClosed k] in
/-- A marked categorification identifies the integral coefficient of any
class with its coordinate in the basis of simple objects. -/
theorem coordinate_eq (r : R) (i : ι) :
    B.basis.repr r i = GrothendieckRing.coordinates k (Q.ringEquiv r) (Q.indices i) := by
  let f : R ≃ₗ[ℤ] GrothendieckRing C := Q.ringEquiv.toAddEquiv.toIntLinearEquiv
  let g := (GrothendieckRing.compositionBasis (C := C) k).coord (Q.indices i)
  have eq : B.basis.coord i = g.comp f.toLinearMap := by
    apply B.basis.ext
    intro j
    change B.basis.repr (B.basis j) i = (GrothendieckRing.compositionBasis k).repr (Q.ringEquiv (B.basis j)) (Q.indices i)
    rw [Q.on_basis, ← GrothendieckRing.compositionBasis_apply k (Q.indices j)]
    rw [Module.Basis.repr_self, Module.Basis.repr_self]
    classical
    by_cases h : j = i <;> simp [h]
  exact DFunLike.congr_fun eq r

/-- Structure constants count multiplicities, also with a decomposable tensor unit
or infinitely many simple labels. -/
theorem coeff_eq_finrank (a b c : ι) :
    B.coeff a b c = (Module.finrank k ((Q.indices c).rep ⟶ (Q.indices a).rep ⊗ (Q.indices b).rep) : ℤ) := by
  rw [PositiveBasis.coeff, coordinate_eq k Q, map_mul, Q.on_basis, Q.on_basis, ← GrothendieckRing.of_tensor]
  exact GrothendieckRing.coordinates_hom k ss _ _

attribute [local instance] AdmitsMultitensor.ofExisting in
/-- The based involution matches the actual duality on simple classes. -/
theorem indices_dualClass (i : ι) :
    Q.indices (B.dual i) = SimpleClass.dual k (Q.indices i) := by
  apply B.dual_embedding S Q.ringEquiv.toRingHom Q.indices.toEmbedding _ i
  intro j
  exact (Q.on_basis j).trans (GrothendieckRing.compositionBasis_apply k (Q.indices j)).symm

end Categorification
end CatLib
