/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:03:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullCenterMorita

/-! # Restricting a commutative central algebra to a module subcategory

If L ∈ Z(C) is commutative, the identity of U(L) is central. Restricting
its action along a fully faithful module functor C_A → C_{U(L)} produces
an algebra morphism L → Z(A).
-/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory MonObj
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
    (P : FullCenter A) (L : Center C) [MonObj L] [IsCommMonObj L]
local notation "U" => Functor.obj (Center.forget C) L

/-- The universal central map ζ : U Z(A) → A preserves the unit and product. -/
def universalHom : (Center.forget C).mapMon.obj (Mon.mk P.obj) ⟶ Mon.mk A :=
  { hom := P.map
    isMonHom_hom := {
      one_hom := by
        change (𝟙 _ ≫ (P.lift _ unit_central).f) ≫ P.map = η[A]
        rw [Category.id_comp,P.fac]
      mul_hom := by
        change (𝟙 _ ≫ (P.lift _ (product_central P.central P.central)).f) ≫ P.map =
          (P.map ⊗ₘ P.map) ≫ μ[A]
        rw [Category.id_comp,P.fac]
        rfl } }

/-- Braided commutativity μ c_{L,L} = μ makes id_{U(L)} central. -/
theorem central_id : IsCentralMap U L (𝟙 _) := by
  change 𝟙 _ ▷ _ ≫ (𝟙 _ ≫ μ[L].f) = (L.2.β L.1).hom ≫ _ ◁ 𝟙 _ ≫ (𝟙 _ ≫ μ[L].f)
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  exact congrArg Center.Hom.f (IsCommMonObj.mul_comm L).symm

variable (F : RightModules A ⥤ RightModules ((Center.forget C).obj L)) [F.LeftLinear C]
  [F.Full] [F.Faithful]

/-- The restriction L → Z(A) acts on m ∈ C_A as L acts on F(m). -/
def restrictHom : L ⟶ P.obj :=
  let b := pullMap F L ⟨𝟙 _,central_id L⟩
  P.lift b.1 b.2

theorem restrictHom_fac :
    (restrictHom P L F).f ≫ P.map = (pullMap F L ⟨𝟙 _,central_id L⟩).1 :=
  P.fac _ _

instance restrictHom_isMonHom : IsMonHom (restrictHom P L F) where
  one_hom := by
    apply P.hom_ext
    change (η[L].f ≫ (restrictHom P L F).f) ≫ P.map = (P.lift _ _).f ≫ P.map
    rw [Category.assoc, restrictHom_fac, P.fac]
    let b : {z // IsCentralMap U L z} := ⟨𝟙 _,central_id L⟩
    have e : (⟨η[L].f ≫ b.1, precomp η[L] b.2⟩ : {z // IsCentralMap U (𝟙_ (Center C)) z}) =
        ⟨η[U],unit_central⟩ := by
      apply Subtype.ext
      change η[L].f ≫ 𝟙 _ = 𝟙 _ ≫ η[L].f
      simp
    have r := pullMap_precomp F η[L] b
    rw [e, pullMap_unit] at r
    exact congrArg Subtype.val r.symm
  mul_hom := by
    apply P.hom_ext
    let f := restrictHom P L F
    change (μ[L].f ≫ f.f) ≫ P.map = ((f.f ⊗ₘ f.f) ≫ (P.lift (Z := P.obj ⊗ P.obj) _ _).f) ≫ P.map
    rw [Category.assoc, Category.assoc, P.fac, product, tensorHom_comp_tensorHom_assoc,
      show f.f ≫ P.map = _ from restrictHom_fac P L F]
    let b : {z // IsCentralMap U L z} := ⟨𝟙 _,central_id L⟩
    have e : (⟨μ[L].f ≫ b.1, precomp μ[L] b.2⟩ : {z // IsCentralMap U (L ⊗ L) z}) =
        ⟨product b.1 b.1,product_central b.2 b.2⟩ := by
      apply Subtype.ext
      change μ[L].f ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ[L].f
      simp
    have r := pullMap_precomp F μ[L] b
    rw [e, pullMap_product] at r
    exact congrArg Subtype.val r.symm

end CatLib.FullCenter
