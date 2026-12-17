/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:54:29 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Super
public import CatLib.TensorCategory.Braided.SymmetricFusion
public import Mathlib.Data.ZMod.Basic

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

namespace SuperVectorSpaces

/-- The group `ℤ/2` in the universe of the scalar field. -/
abbrev ParityGroup := ULift.{u} (Multiplicative (ZMod 2))

/-- The generator acts as `+1` on even vectors and `−1` on odd vectors. -/
def generator : ParityGroup.{u} := ⟨Multiplicative.ofAdd 1⟩

theorem generator_sq : generator.{u} * generator = 1 := by
  apply ULift.ext
  change (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1
  decide

theorem eq_one_or_generator (g : ParityGroup.{u}) : g = 1 ∨ g = generator := by
  have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  exact (h g.down).imp (fun e => ULift.ext e) (fun e => ULift.ext e)

end SuperVectorSpaces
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
    have ne : generator.{u} ≠ 1 := fun e =>
      (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (congrArg ULift.down e)
    rcases eq_one_or_generator g with rfl|rfl <;> rcases eq_one_or_generator h with rfl|rfl <;>
      simp [generator_sq,ne]
    apply LinearMap.ext
    intro x
    change x = - -x
    exact (neg_neg x).symm

/-- The purely odd line `Πk`. -/
def oddLine : SVec k := FDRep.of (sign k)

variable [CharZero k]

/-- The parity automorphism on the odd line is the negative identity. -/
theorem parity_oddLine :
    (Tannaka.groupParity (FGModuleCat k) generator.{u} (fun g => mul_comm g _) generator_sq).app
      (FDRep.of (sign k)) = -𝟙 _ := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  change sign k generator = -1
  have ne : generator.{u} ≠ 1 := fun e =>
    (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (congrArg ULift.down e)
  simp [sign,ne]

/-- Two odd lines cross with a minus sign. -/
theorem oddLine_crossing :
    (β_ (oddLine k) (oddLine k)).hom = -𝟙 _ := by
  let L : FDRep k ParityGroup.{u} := FDRep.of (sign k)
  let z := Tannaka.groupParity (FGModuleCat k) generator.{u} (fun g => mul_comm g _) generator_sq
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
