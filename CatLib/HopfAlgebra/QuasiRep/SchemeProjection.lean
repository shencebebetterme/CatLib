/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:18:21 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.CoordinateRestriction

/-! # Scheme projections from a factorization and their action on points -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open TensorProduct QuasiBialgebra QuasiBialgebra.Character WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
universe u
variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (f : A →ₐc[k] B) (g : A →ₐc[k] C)

/-- Pullback along the multiplication map G₁ × G₂ → G. -/
def productMap : A →ₐ[k] B ⊗[k] C :=
  (Algebra.TensorProduct.map f.toAlgHom g.toAlgHom).comp (Bialgebra.comulAlgHom k A)

variable (e : Function.Bijective (productMap f g))
    {R : Type u} [CommRing R] [Bialgebra k R]
local notation "X" => WithConv (B →ₐ[k] R)
local notation "Y" => WithConv (C →ₐ[k] R)
local notation "Z" => WithConv (A →ₐ[k] R)
local notation "E" => AlgEquiv.ofBijective (productMap f g) e

def fst : B →ₐ[k] A := (E).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft
def snd : C →ₐ[k] A := (E).symm.toAlgHom.comp Algebra.TensorProduct.includeRight

private theorem inverse_product (a : X) (b : Y) :
    (pull f.toAlgHom a * pull g.toAlgHom b).ofConv.comp (E).symm.toAlgHom =
      Algebra.TensorProduct.lift a.ofConv b.ofConv (fun _ _ => Commute.all _ _) := by
  let L := Algebra.TensorProduct.lift a.ofConv b.ofConv (fun _ _ => Commute.all _ _)
  have h : L.comp (Algebra.TensorProduct.map f.toAlgHom g.toAlgHom) =
      eval₂ (pull f.toAlgHom a) (pull g.toAlgHom b) := by
    ext x <;> simp [L,pull,eval₂]
  apply AlgHom.ext
  intro t
  obtain ⟨x,rfl⟩ := (E).surjective t
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply,← eval_comul,← h]
  rfl

theorem fst_mul (a : X) (b : Y) :
    pull (fst f g e) (pull f.toAlgHom a * pull g.toAlgHom b) = a := by
  apply ofConv_injective
  change ((pull f.toAlgHom a * pull g.toAlgHom b).ofConv.comp (E).symm.toAlgHom).comp
    Algebra.TensorProduct.includeLeft = _
  rw [inverse_product]
  ext x
  simp

theorem snd_mul (a : X) (b : Y) :
    pull (snd f g e) (pull f.toAlgHom a * pull g.toAlgHom b) = b := by
  apply ofConv_injective
  change ((pull f.toAlgHom a * pull g.toAlgHom b).ofConv.comp (E).symm.toAlgHom).comp
    Algebra.TensorProduct.includeRight = _
  rw [inverse_product]
  ext x
  simp

theorem subgroup_unit {D : Type u} [CommRing D] [HopfAlgebra k D] (i : A →ₐc[k] D) :
    pull i.toAlgHom (1 : WithConv (D →ₐ[k] R)) = 1 :=
  pull_unit _ (CoalgHomClass.counit_comp_apply i)

theorem proj_fst (a : X) :
    pull (fst f g e) (pull f.toAlgHom a) = a ∧ pull (snd f g e) (pull f.toAlgHom a) = 1 := by
  simpa only [subgroup_unit,mul_one] using And.intro (fst_mul f g e a 1) (snd_mul f g e a 1)

theorem proj_snd (b : Y) :
    pull (fst f g e) (pull g.toAlgHom b) = 1 ∧ pull (snd f g e) (pull g.toAlgHom b) = b := by
  simpa only [subgroup_unit,one_mul] using And.intro (fst_mul f g e 1 b) (snd_mul f g e 1 b)

theorem proj_unit :
    pull (fst f g e) (1 : Z) = 1 ∧ pull (snd f g e) (1 : Z) = 1 := by
  simpa only [subgroup_unit] using proj_fst f g e (1 : X)

end CatLib.CoordinateCocycle
