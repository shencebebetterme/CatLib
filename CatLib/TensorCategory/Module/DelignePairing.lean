/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:45:06 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneHom
public import CatLib.TensorCategory.Distinguished.ProjectivePairing
public import Mathlib.LinearAlgebra.Contraction

/-! # Pairing projectives with the unit of an exterior product

On a pure projective the duality is the tensor product of the dualities
in the two factors. Naturality holds for every endomorphism of the pure
object, since the Deligne Hom formula expresses it as a sum of pure maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod TensorProduct

universe u v w l
variable {k : Type l} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
local notation "J" => ObjectProperty.FullSubcategory.obj (DeligneTensorProduct.tensor T)
local notation "U" => 𝟙_ C
variable (t : Radford.Pairing k (𝟙_ C)) (G : C) [Projective G]
local notation "Q" => Functor.obj (J) (G, G)
local notation "I" => Functor.obj (J) (U, U)

/-- On a pure pair the two pairings multiply. -/
def exteriorForm : (Q ⟶ I) ≃ₗ[k] Module.Dual k (I ⟶ Q) :=
  (T.homEquiv G U G U).symm ≪≫ₗ TensorProduct.congr (t.form G) (t.form G) ≪≫ₗ
    TensorProduct.dualDistribEquiv k _ _ ≪≫ₗ (T.homEquiv U G U G).symm.dualMap

theorem exteriorForm_pure (f g : G ⟶ U) (a b : U ⟶ G) :
    T.exteriorForm t G ((J).map (f ×ₘ g)) ((J).map (a ×ₘ b)) =
      t.form G g b * t.form G f a := by
  rw [← T.homEquiv_tmul f g, ← T.homEquiv_tmul a b]
  simp only [exteriorForm, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, TensorProduct.dualDistribEquiv_tmul_tmul]

/-- Induction on an exterior Hom, using the linear Deligne universal property. -/
theorem induction_hom {X Y Z W : C} (p : ((J).obj (X, Y) ⟶ (J).obj (Z, W)) → Prop)
    (pure : ∀ (f : X ⟶ Z) (g : Y ⟶ W), p ((J).map (f ×ₘ g)))
    (add : ∀ x y, p x → p y → p (x + y)) (f) : p f := by
  obtain ⟨z, rfl⟩ := (T.homEquiv X Z Y W).surjective f
  induction z using TensorProduct.inductionOn with
  | tmul a b => simpa using pure a b
  | add x y hx hy => simpa using add _ _ hx hy

theorem exteriorForm_natural (s : Q ⟶ Q) (f : Q ⟶ I) (a : I ⟶ Q) :
    T.exteriorForm t G (s ≫ f) a = T.exteriorForm t G f (a ≫ s) := by
  induction s using T.induction_hom with
  | add x y hx hy => simp [Preadditive.add_comp, Preadditive.comp_add, hx, hy]
  | pure s₁ s₂ =>
    induction f using T.induction_hom with
    | add x y hx hy => simp [Preadditive.comp_add, hx, hy]
    | pure f₁ f₂ =>
      induction a using T.induction_hom with
      | add x y hx hy => simp [Preadditive.add_comp, hx, hy]
      | pure a₁ a₂ =>
        rw [← (J).map_comp, ← (J).map_comp]
        change T.exteriorForm t G ((J).map ((s₁ ≫ f₁) ×ₘ (s₂ ≫ f₂))) ((J).map (a₁ ×ₘ a₂)) =
          T.exteriorForm t G ((J).map (f₁ ×ₘ f₂)) ((J).map ((a₁ ≫ s₁) ×ₘ (a₂ ≫ s₂)))
        rw [exteriorForm_pure, exteriorForm_pure, t.natural, t.natural]

end CatLib.DeligneTensorProduct
