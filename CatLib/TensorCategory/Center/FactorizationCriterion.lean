/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:21:22 +08:00
-/
module

public import CatLib.TensorCategory.Center.Factorizable

/-! # Testing a center factorization on its two exterior inclusions

A strong monoidal functor out of a product is the tensor product of its
restrictions to the two factors. Hence the last comparison in EGNO 8.6.3
only requires identifying the two central embeddings separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.Monoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {B D A : Type*} [Category* B] [Category* D] [Category* A]
    [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory A]

/-- Split `(X,Y)` as `(X,𝟙) ⊗ (𝟙,Y)` inside a strong monoidal functor. -/
def productFactorIso (V : B × D ⥤ A) [V.Monoidal] :
    (Prod.sectL B (𝟙_ D) ⋙ V).prod (Prod.sectR (𝟙_ B) D ⋙ V) ⋙ tensor A ≅ V :=
  NatIso.ofComponents (fun p => μIso V (p.1,𝟙_ D) (𝟙_ B,p.2) ≪≫
    V.mapIso ((ρ_ p.1).prod (λ_ p.2))) (by
      intro p q f
      change (V.map (f.1 ×ₘ 𝟙 _) ⊗ₘ V.map (𝟙 _ ×ₘ f.2)) ≫ Functor.LaxMonoidal.μ V _ _ ≫ V.map _ =
        (Functor.LaxMonoidal.μ V _ _ ≫ V.map _) ≫ V.map f
      rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← V.map_comp, ← V.map_comp]
      congr 2
      ext <;> simp)

universe u v
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [MultitensorCategory k C]
    [BraidedCategory C] {P : Type*} [Category* P] [Abelian P] [Linear k P] [MonoidalCategory P]
    (T : DeligneTensorProduct.{v,max u v} k C C P) [T.tensor.obj.Monoidal]

/-- To establish factorizability from a linear tensor equivalence it suffices
to identify the restrictions along the positive and negative inclusions. -/
theorem isFactorizable_of_sections (L : P ≌ Center C) [L.functor.Monoidal] [L.functor.Linear k]
    (a : (Prod.sectL C (𝟙_ C) ⋙ T.tensor.obj) ⋙ L.functor ≅ Center.ofBraided C)
    (b : (Prod.sectR (𝟙_ C) C ⋙ T.tensor.obj) ⋙ L.functor ≅ reverseBraided (A := C)) :
    IsFactorizable k C T := by
  let V := T.tensor.obj ⋙ L.functor
  let i := (Functor.associator _ _ _).symm ≪≫ a
  let j := (Functor.associator _ _ _).symm ≪≫ b
  exact (isFactorizable_iff_exists_equivalence k C T).2 ⟨L,inferInstance,
    ⟨(productFactorIso V).symm ≪≫ Functor.isoWhiskerRight (NatIso.prod i j) (tensor (Center C))⟩⟩

end CatLib.FusionCenter
