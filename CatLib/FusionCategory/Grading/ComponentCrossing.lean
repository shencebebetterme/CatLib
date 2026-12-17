/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:29:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCenter
public import CatLib.FusionCategory.Morita.TranslationIsomorphism
public import CatLib.CategoryTheory.Monoidal.CrossingComposition

/-!
# Crossing the neutral center through a homogeneous object

Write `T_g` for the center equivalence of degree `g`. For `m ∈ C_(g⁻¹)`
there are natural isomorphisms `Z ⊗ m ≅ m ⊗ T_g(Z)`. The monoidal maps
`T_a(T_b(Z)) ≅ T_(ab)(Z)` are obtained by comparing the crossing for
`m ⊗ n` with the iterated crossing through `m` and then through `n`.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §§5–6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAutEquivClass
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]

/-- On the piece `M_(g⁻¹)` the chosen center action `T_g` identifies
left translation by `Z` with right translation by `T_g(Z)`. -/
def PicardMultiplication.inverseTranslation (P : PicardMultiplication k G C) (g : G) :
    CentralTranslationComparison (P.piece g⁻¹).carrier
      (P.centerRepresentatives.F g ⋙ CenterOpposite.functor C) := by
  refine Classical.choice (((P.hasInverse g⁻¹).isomorphic_iff_translation _).mp ?_)
  apply (BraidedAutEquivClass.of_eq_iff (F := (P.hasInverse g⁻¹).centerEquivalence)
    (G := P.centerRepresentatives.T g)).mp
  rw [P.centerRepresentatives.represents]
  have eq := map_inv P.centerHom g
  change (BraidedAutEquivClass.of (P.hasInverse g⁻¹).centerEquivalence)⁻¹ =
    (P.centerHom g)⁻¹ at eq
  exact inv_injective eq

namespace FusionGrading
attribute [local instance] neutralFusionCategory
variable [Fintype (SimpleClass C)] (γ : FusionGrading k C G) (hf : γ.IsFaithful)

local notation "sys" => γ.picardMultiplication hf
local notation "R" => PicardMultiplication.centerRepresentatives (sys)
local notation "B" => γ.Component 1
local notation "T" a:max => Representatives.F (R) a

/-- The crossing `Z ⊗ m ≅ m ⊗ T_g(Z)` in the ambient fusion category. -/
def componentCrossing (g : G) (Z : Center B) (m : γ.Component g⁻¹) :
    Z.1.obj ⊗ m.obj ≅ m.obj ⊗ ((T g).obj Z).1.obj :=
  (γ.component k C g⁻¹).ι.mapIso (((sys).inverseTranslation g).iso Z m)

/-- Naturality as a function of `m ∈ C_(g⁻¹)`. -/
@[reassoc] theorem componentCrossing_naturality (g : G) (Z : Center B)
    {m n : γ.Component g⁻¹} (f : m ⟶ n) :
    Z.1.obj ◁ f.hom ≫ (γ.componentCrossing hf g Z n).hom =
      (γ.componentCrossing hf g Z m).hom ≫ f.hom ▷ ((T g).obj Z).1.obj :=
  congrArg (γ.component k C g⁻¹).ι.map (((sys).inverseTranslation g).naturality Z f)

/-- Naturality as a function of `Z ∈ Z(C₁)`. -/
@[reassoc] theorem componentCrossing_center (g : G) {Z W : Center B} (f : Z ⟶ W)
    (m : γ.Component g⁻¹) :
    f.f.hom ▷ m.obj ≫ (γ.componentCrossing hf g W m).hom =
      (γ.componentCrossing hf g Z m).hom ≫ m.obj ◁ ((T g).map f).f.hom :=
  congrArg (γ.component k C g⁻¹).ι.map (((sys).inverseTranslation g).naturality_center f m)

/-- The homogeneous tensor product with the output degree named by `a*b = t`. -/
abbrev inverseProduct {a b t : G} (e : a*b = t)
    (m : γ.Component b⁻¹) (n : γ.Component a⁻¹) : γ.Component t⁻¹ :=
  (γ.balancedTensorTo (show b⁻¹*a⁻¹ = t⁻¹ by rw [← e, mul_inv_rev])).toFunctor.obj (m,n)

/-- Existence of a monoidal comparison computing the crossing of every
product of homogeneous objects. -/
theorem exists_componentComparison (a b : G) :
    ∃ v : T b ⋙ T a ≅ T (a*b), v.hom.IsMonoidal ∧
      ∀ (Z : Center B) (m : γ.Component b⁻¹) (n : γ.Component a⁻¹),
      crossTensorTo (γ.componentCrossing hf b Z m).hom
          (γ.componentCrossing hf a ((T b).obj Z) n).hom ≫
        (m.obj ⊗ n.obj) ◁ (v.hom.app Z).f.hom =
          (γ.componentCrossing hf (a*b) Z (γ.inverseProduct rfl m n)).hom := by
  let e := (mul_inv_rev a b).symm
  obtain ⟨v,hv,h⟩ := BimoduleTensorProduct.exists_transport_iso
    (M := γ.componentBimodule b⁻¹) (N := γ.componentBimodule a⁻¹)
    (P := γ.componentBimodule (a*b)⁻¹) (γ.componentProductTo hf e)
    ((sys).hasInverse (a*b)⁻¹) ((sys).inverseTranslation b) ((sys).inverseTranslation a)
    ((sys).inverseTranslation (a*b))
  refine ⟨v,hv,fun Z m n => ?_⟩
  have eq := congrArg (γ.component k C (a*b)⁻¹).ι.map (h Z m n)
  change ((α_ Z.1.obj m.obj n.obj).inv ≫
      ((γ.componentCrossing hf b Z m).hom ⊗ₘ 𝟙 n.obj) ≫ (α_ _ _ _).hom ≫
      (𝟙 m.obj ⊗ₘ (γ.componentCrossing hf a ((T b).obj Z) n).hom) ≫ (α_ _ _ _).inv) ≫
      (m.obj ⊗ n.obj) ◁ (v.hom.app Z).f.hom = _ at eq
  rw [tensorHom_id, id_tensorHom] at eq
  exact eq

/-- Multiplication on the action representatives, computed by central translation. -/
def componentComparisons : (R).Comparisons where
  iso a b := (γ.exists_componentComparison hf a b).choose
  monoidal a b := (γ.exists_componentComparison hf a b).choose_spec.1

/-- The crossing for `m ⊗ n` is the composite of the two crossings
followed by the chosen multiplication map on the output. -/
theorem componentCrossing_product {a b t : G} (e : a*b = t)
    (Z : Center B) (m : γ.Component b⁻¹) (n : γ.Component a⁻¹) :
    (γ.componentCrossing hf t Z (γ.inverseProduct e m n)).hom =
      crossTensorTo (γ.componentCrossing hf b Z m).hom
        (γ.componentCrossing hf a ((T b).obj Z) n).hom ≫
        (m.obj ⊗ n.obj) ◁ ((γ.componentComparisons hf).cmp a b t e Z).f.hom := by
  subst t
  rw [Representatives.Comparisons.cmp_rfl]
  exact ((γ.exists_componentComparison hf a b).choose_spec.2 Z m n).symm

end FusionGrading
end CatLib
