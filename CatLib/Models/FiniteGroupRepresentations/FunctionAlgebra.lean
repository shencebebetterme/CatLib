/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:27:26 +08:00
-/
module

public import Mathlib.RepresentationTheory.Tannaka
public import CatLib.TensorCategory.Module.AlgebraObjects

/-! # The regular function algebra in `Repₖ(G)`

The pointwise algebra of functions on a finite group carries the left
regular action `(s · f)(x) = f(s⁻¹ x)`. Right translations are algebra
automorphisms in this category. The constant functions are a direct
summand when the group order is invertible in `k`.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory TannakaDuality.FiniteGroup
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k G : Type u) [Field k] [Group G] [Finite G]

/-- The left regular representation on functions on `G`. -/
abbrev functions : FDRep k G := FDRep.of leftRegular

/-- The constant-function map `k → kᴳ`. -/
def constant : 𝟙_ (FDRep k G) ⟶ functions k G where
  hom := InducedCategory.homMk (ModuleCat.ofHom (Algebra.linearMap k (G → k)))
  comm _ := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Pointwise product on the regular function representation. -/
def pointwise : functions k G ⊗ functions k G ⟶ functions k G where
  hom := InducedCategory.homMk (ModuleCat.ofHom (LinearMap.mul' k (G → k)))
  comm _ := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    rfl

/-- The algebra `Fun(G,k)` in `FDRep k G`, with the left regular action. -/
def functionAlgebra : Mon (FDRep k G) where
  X := functions k G
  mon := {
    one := constant k G
    mul := pointwise k G
    one_mul := by
      apply Action.hom_ext
      rw [Action.leftUnitor_hom_hom]
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      rfl
    mul_one := by
      apply Action.hom_ext
      rw [Action.rightUnitor_hom_hom]
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      have eq (a : k) (f : G → k) : f * algebraMap k (G → k) a = a • f := by
        rw [Algebra.smul_def, mul_comm]
      exact eq y x
    mul_assoc := by
      apply Action.hom_ext
      simp only [Action.comp_hom, Action.associator_hom_hom]
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x z
      induction x using TensorProduct.inductionOn with
      | tmul x y => exact mul_assoc (x : G → k) y z
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb] }

instance functionAlgebra_comm : IsCommMonObj (functionAlgebra k G).X where
  mul_comm := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    have eq (a b : G → k) : a * b = b * a := mul_comm _ _
    exact eq y x

/-- Right multiplication on the argument commutes with the left action. -/
def translate (g : G) : (functionAlgebra k G).X ⟶ (functionAlgebra k G).X where
  hom := InducedCategory.homMk (ModuleCat.ofHom (rightRegular g))
  comm s := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    funext x
    exact congrArg (f : G → k) (mul_assoc s⁻¹ x g).symm

instance translate_isMonHom (g : G) : IsMonHom (translate k G g) where
  one_hom := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  mul_hom := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    rfl

/-- The action `G → Endₐ(Fun(G,k))`, `R_g(f)(x) = f(xg)`. -/
def rightTranslation : G →* End (functionAlgebra k G) where
  toFun g := End.of ⟨translate k G g⟩
  map_one' := End.ext (Mon.Hom.ext (Action.hom_ext _ _
    (InducedCategory.hom_ext (ModuleCat.hom_ext (map_one (rightRegular (k := k) (G := G)))))))
  map_mul' g h := End.ext (Mon.Hom.ext (Action.hom_ext _ _
    (InducedCategory.hom_ext (ModuleCat.hom_ext (map_mul (rightRegular (k := k)) g h)))))

@[simp] theorem rightTranslation_apply (g : G) (f : G → k) (x : G) :
    ((rightTranslation k G g).asHom.hom.hom.hom.hom f : G → k) x = f (x*g) := rfl

section Average
variable [Fintype G]

/-- Averaging `f ↦ |G|⁻¹ ∑ x, f(x)` is an equivariant map to the trivial line. -/
def average : (functionAlgebra k G).X ⟶ 𝟙_ (FDRep k G) where
  hom := InducedCategory.homMk (ModuleCat.ofHom
    ((Fintype.card G : k)⁻¹ • ∑ x : G, LinearMap.proj x : (G → k) →ₗ[k] k))
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    let a := ((Fintype.card G : k)⁻¹ • ∑ x : G, LinearMap.proj x : (G → k) →ₗ[k] k)
    change a (leftRegular g f) = a f
    simp only [a, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      leftRegular_apply]
    exact congrArg ((Fintype.card G : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g⁻¹) f)

/-- If `|G|` is invertible, averaging is a retraction of the algebra unit. -/
instance functionAlgebra_splitUnit [NeZero (Nat.card G : k)] :
    IsSplitMono (MonObj.one (X := (functionAlgebra k G).X)) := by
  refine IsSplitMono.mk' ⟨average k G, ?_⟩
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((Fintype.card G : k)⁻¹ • ∑ g : G, LinearMap.proj g : (G → k) →ₗ[k] k)
    (fun _ => (x : k)) = x
  have hn : (Fintype.card G : k) ≠ 0 := by rw [← Nat.card_eq_fintype_card]; exact NeZero.ne _
  simp [LinearMap.sum_apply, nsmul_eq_mul, hn]

end Average
end CatLib.FiniteGroupRepresentations
