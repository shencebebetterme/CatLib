/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:28:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Diagonal
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.CategoryTheory.Abelian.DeligneHom

/-! # The diagonal in a Deligne product

In §8.2 of Hexagon 2612.01644v2, the second tensor factor has reversed
monoidal product. Its arrows retain their direction. The Deligne Hom
formula identifies the formal exterior endomorphism algebra with the
actual endomorphisms in this product, preserving powers and their action
on the spaces of columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalOpposite FusionCenter
open scoped TensorProduct CategoryTheory.Prod

universe l v
attribute [local instance] FusionCategory.reverseTensor

variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [Abelian E] [Linear k E] [EnoughProjectives E]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E)
local notation "J" => T.tensor.obj

/-- The exterior Hom formula with the second arrow read in the tensor opposite. -/
def deligneHom (X Y V W : C) :
    ((X ⟶ V) ⊗[k] (Y ⟶ W)) ≃ₗ[k] ((J).obj (X, mop Y) ⟶ (J).obj (V, mop W)) :=
  let e : (Y ⟶ W) ≃ₗ[k] (mop Y ⟶ mop W) :=
    { toFun := Quiver.Hom.mop
      invFun := Quiver.Hom.unmop
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  TensorProduct.congr (LinearEquiv.refl k _) e ≪≫ₗ T.homEquiv X V (mop Y) (mop W)

variable {X Y V W P Q : C}

/-- On pure tensors the Hom formula is the exterior product of arrows. -/
@[simp] theorem deligneHom_tmul (x : X ⟶ V) (y : Y ⟶ W) :
    deligneHom k T X Y V W (x ⊗ₜ[k] y) = (J).map (x ×ₘ y.mop) :=
  T.homEquiv_tmul x y.mop

/-- Composition in the linear tensor product is carried to composition
in the Deligne product. -/
theorem deligneHom_comp (f : (X ⟶ V) ⊗[k] (Y ⟶ W)) (g : (V ⟶ P) ⊗[k] (W ⟶ Q)) :
    deligneHom k T X Y P Q
      (LinearTensorProduct.composition (⟨X, Y⟩ : LinearTensorProduct k C C)
        ⟨V, W⟩ ⟨P, Q⟩ f g) =
      deligneHom k T X Y V W f ≫ deligneHom k T V W P Q g := by
  induction f using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, h₁, h₂]
  | tmul x y =>
    induction g using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, Preadditive.comp_add, h₁, h₂]
    | tmul a b =>
      change deligneHom k T X Y P Q ((x ≫ a) ⊗ₜ[k] (y ≫ b)) = _
      rw [deligneHom_tmul, deligneHom_tmul, deligneHom_tmul, ← Functor.map_comp]
      rfl

/-- The isomorphism of endomorphism algebras at `V ⊠ V`. -/
def deligneEndEquiv (V : C) :
    End (exteriorSquare k V) ≃ₐ[k] End ((J).obj (V, mop V)) :=
  AlgEquiv.ofLinearEquiv
    (End.linearEquiv ≪≫ₗ deligneHom k T V V V V ≪≫ₗ End.linearEquiv.symm)
    (by
      apply End.ext
      change deligneHom k T V V V V (𝟙 V ⊗ₜ[k] 𝟙 V) = 𝟙 _
      rw [deligneHom_tmul]
      exact (J).map_id _)
    (by
      intro f g
      apply End.ext
      exact deligneHom_comp k T (X := V) (Y := V) (V := V) (W := V)
        (P := V) (Q := V) g.asHom f.asHom)

/-- The action on multiplicities corresponds to postcomposition in the
Deligne product. -/
theorem deligneHom_blockAction (t : End (exteriorSquare k V))
    (z : (X ⟶ V) ⊗[k] (Y ⟶ V)) :
    deligneHom k T X Y V V (blockAction k X Y V t z) =
      deligneHom k T X Y V V z ≫ (deligneEndEquiv k T V t).asHom :=
  deligneHom_comp k T (P := V) (Q := V) z t.asHom

variable [IsAlgClosed k] (p : PivotalStructure C)

/-- The diagonal endomorphism `D • ∑ i, f i ⊠ g i` in the Deligne product. -/
def deligneDiagonal (V : C) (D : k) : End ((J).obj (V, mop V)) :=
  deligneEndEquiv k T V (diagonal k p V D)

/-- The transported diagonal is the sum of the actual exterior arrows for
any trace-dual family. -/
theorem deligneDiagonal_eq_sum {ι : Type*} [Fintype ι] {f g : ι → (V ⟶ V)}
    (D : k) (h : TraceDual k p f g) :
    (deligneDiagonal k T p V D).asHom = D • ∑ i, (J).map (f i ×ₘ (g i).mop) := by
  change deligneHom k T V V V V (traceTensor k p V D) = _
  rw [traceTensor_eq_sum k p D h, map_smul, map_sum]
  simp only [deligneHom_tmul]

/-- All powers of the diagonal are preserved by the algebra identification. -/
theorem deligneDiagonal_pow (V : C) (D : k) (n : ℕ) :
    deligneDiagonal k T p V D ^ n = deligneEndEquiv k T V (diagonal k p V D ^ n) :=
  (map_pow (deligneEndEquiv k T V) _ _).symm

/-- On the exterior product of two columns of the same simple type, the
diagonal exchanges the columns and multiplies by the dimension ratio. -/
theorem deligneDiagonal_flip [Simple X] (D : k) (x y : X ⟶ V) :
    (J).map (x ×ₘ y.mop) ≫ (deligneDiagonal k T p V D).asHom =
      (D / pivotalDimension k p X) • (J).map (y ×ₘ x.mop) := by
  rw [← deligneHom_tmul, deligneDiagonal, ← deligneHom_blockAction, diagonal_action]
  simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    map_smul, deligneHom_tmul]

/-- Even powers act by the scalar on every column in the actual Deligne
product, including columns which are sums of exterior products. -/
theorem deligneDiagonal_even_pow [Simple X] (D : k) (n : ℕ)
    (u : (J).obj (X, mop X) ⟶ (J).obj (V, mop V)) :
    u ≫ (deligneDiagonal k T p V D ^ (2 * n)).asHom =
      (D / pivotalDimension k p X) ^ (2 * n) • u := by
  obtain ⟨z, rfl⟩ := (deligneHom k T X X V V).surjective u
  rw [deligneDiagonal_pow, ← deligneHom_blockAction, diagonal_even_pow]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul]

end CatLib.Frobenius
