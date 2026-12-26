/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:54:29 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Super
public import CatLib.TensorCategory.Braided.SymmetricFusion
public import CatLib.Models.SuperVectorSpaces.ParityGroup

/-! # The symmetric fusion category of super vector spaces

We use `sVecₖ = Repₖ(ℤ/2,u)`, where `u` is the nonidentity group element.
The underlying tensor category is that of finite-dimensional representations
and the symmetry is the Koszul crossing. The type synonym keeps this symmetry
separate from the ordinary crossing on representations.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u

open SuperVectorSpaces

/-- Finite-dimensional super vector spaces and parity-preserving linear maps. -/
def SVec (k : Type u) [Field k] := FDRep k ParityGroup.{u}

namespace SVec
variable (k : Type u) [Field k]

instance : Category.{u} (SVec k) := inferInstanceAs (Category (FDRep k ParityGroup.{u}))

/-- The fusion structure of `sVec` with its Koszul symmetry. -/
instance [CharZero k] : SymmetricFusionCategory k (SVec k) := by
  letI := FiniteGroupRepresentations.rigid k ParityGroup.{u}
  letI := FusionCategory.ofExisting k (FDRep k ParityGroup.{u})
  exact { toFusionCategory := inferInstanceAs (FusionCategory k (FDRep k ParityGroup.{u}))
          braided := (Tannaka.representationSymmetry k generator (fun g => mul_comm g _) generator_sq).toBraidedCategory
          symmetry := (Tannaka.representationSymmetry k generator (fun g => mul_comm g _) generator_sq).symmetry }

/-- The sign character `χ(1) = 1`, `χ(u) = −1`. -/
def sign : Representation k ParityGroup.{u} k where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    have ne := generator_ne_one.{u}
    rcases eq_one_or_generator g with rfl|rfl <;> rcases eq_one_or_generator h with rfl|rfl <;>
      simp [generator_sq,ne]
    apply LinearMap.ext
    intro x
    change x = - -x
    exact (neg_neg x).symm

/-- The purely odd line `Πk`. -/
def oddLine : SVec k := FDRep.of (sign k)

variable [CharZero k]

/-- The parity operator is the action of the nonidentity element of the parity group. -/
def parity : Parity (SVec k) :=
  Tannaka.groupParity (FGModuleCat k) generator.{u} (fun g => mul_comm g _) generator_sq

theorem parity_unit : (parity k).app (𝟙_ (SVec k)) = 𝟙 _ :=
  rfl

/-- The parity automorphism on the odd line is the negative identity. -/
theorem parity_oddLine :
    (parity k).app (oddLine k) = -𝟙 _ := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  change sign k generator = -1
  have ne := generator_ne_one.{u}
  simp [sign,ne]

/-- Two odd lines cross with a minus sign. -/
theorem oddLine_crossing :
    (β_ (oddLine k) (oddLine k)).hom = -𝟙 _ := by
  let L : FDRep k ParityGroup.{u} := FDRep.of (sign k)
  let z := parity k
  have zL : z.app L = -𝟙 L := parity_oddLine k
  have p : Parity.even k (z.app L) = 0 := by simp [Parity.even,zL]
  have q : Parity.odd k (z.app L) = 𝟙 L := by
    simpa only [p,zero_add] using Parity.even_add_odd k (z.app L)
  have flip : (β_ L L).hom = 𝟙 _ := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (y : k) ⊗ₜ[k] (x : k) = (x : k) ⊗ₜ[k] (y : k)
    apply (TensorProduct.lid k k).injective
    exact mul_comm _ _
  change Parity.sign k (z.app L) (z.app L) ≫ (β_ L L).hom = -𝟙 _
  rw [Parity.sign, p, q, zL, flip, MonoidalPreadditive.zero_tensor, zero_add, Category.comp_id,
    id_tensorHom, show L ◁ (-𝟙 L) = -(L ◁ 𝟙 L) from (tensorLeft L).map_neg, whiskerLeft_id]

end SVec
end CatLib
