/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:50:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullCenterRestriction

/-! # Central algebra quotients

For a commutative algebra L in Z(C), an algebra epimorphism U(L) → A
is central when U(L) ⊗ - preserves that epimorphism. It therefore
induces a canonical algebra morphism L → Z(A).
-/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory
open scoped MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
    (P : FullCenter A) {L : Center C} [MonObj L]
    (f : (Center.forget C).obj L ⟶ A) [IsMonHom f]

/-- If U(L) ⊗ f is epic, μ_A(f ⊗ 1) = μ_A(1 ⊗ f)c_{L,A}
follows from the braided commutativity of L. -/
theorem central_of_epi [IsCommMonObj L] [Epi (L.1 ◁ f)] : IsCentralMap A L f := by
  unfold IsCentralMap
  apply (cancel_epi (L.1 ◁ f)).mp
  rw [HalfBraiding.naturality_assoc,← Category.assoc,← MonoidalCategory.tensorHom_def',
    ← Category.assoc (f ▷ L.1),← MonoidalCategory.tensorHom_def]
  erw [← IsMonHom.mul_hom f]
  change (𝟙 _ ≫ μ[L].f) ≫ f = (L.2.β L.1).hom ≫ (𝟙 _ ≫ μ[L].f) ≫ f
  simp only [Category.id_comp,← Category.assoc]
  exact congrArg (fun m : L ⊗ L ⟶ L => m.f ≫ f) (IsCommMonObj.mul_comm L).symm

/-- Lifting a central algebra morphism through the universal map
ζ : U Z(A) → A preserves the unit and multiplication. -/
theorem lift_isMonHom (cent : IsCentralMap A L f) : IsMonHom (P.lift f cent) where
  one_hom := by
    apply P.hom_ext
    change (η[L].f ≫ (P.lift f cent).f) ≫ P.map = (P.lift _ _).f ≫ P.map
    rw [Category.assoc,P.fac,P.fac]
    have eq := IsMonHom.one_hom f
    change (𝟙 _ ≫ η[L].f) ≫ f = η[A] at eq
    rwa [Category.id_comp] at eq
  mul_hom := by
    apply P.hom_ext
    let g := P.lift f cent
    change (μ[L].f ≫ g.f) ≫ P.map = ((g.f ⊗ₘ g.f) ≫ (P.lift (Z := P.obj ⊗ P.obj) _ _).f) ≫ P.map
    have fac : g.f ≫ P.map = f := P.fac f cent
    rw [Category.assoc,Category.assoc,fac,P.fac,product,tensorHom_comp_tensorHom_assoc,fac]
    have eq := IsMonHom.mul_hom f
    change (𝟙 _ ≫ μ[L].f) ≫ f = _ at eq
    rwa [Category.id_comp] at eq

end CatLib.FullCenter
