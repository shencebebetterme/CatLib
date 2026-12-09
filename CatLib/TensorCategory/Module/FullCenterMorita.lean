module

public import CatLib.TensorCategory.Module.FullCenterFamilies
public import CatLib.TensorCategory.Module.AlgebraMorita
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # Morita invariance of the full center

A module equivalence transports central operations, and preserves the unit
operation and composition. The representing full centers are therefore
isomorphic as commutative algebras in the Drinfeld center (Davydov, §6).
-/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C} [MonObj A] [MonObj B]
  (F : RightModules A ⥤ RightModules B) [F.LeftLinear C] [F.IsEquivalence]

/-- A module equivalence identifies the central maps into the two algebras. -/
def centralMapEquiv (Z : Center C) :
    {z : Z.1 ⟶ B // IsCentralMap B Z z} ≃ {z : Z.1 ⟶ A // IsCentralMap A Z z} :=
  familyEquiv.trans ((ModuleCentralFamily.pullEquiv F).trans familyEquiv.symm)

/-- Two central maps correspond exactly when their operations intertwine
with the lineator of `F` on every right module. -/
theorem centralMapEquiv_eq_iff {Z : Center C} (b : {z : Z.1 ⟶ B // IsCentralMap B Z z})
    (a : {z : Z.1 ⟶ A // IsCentralMap A Z z}) : centralMapEquiv F Z b = a ↔
    ∀ m, μₗ F Z.1 m ≫ F.map (operationHom a.1 a.2 m) = operationHom b.1 b.2 (F.obj m) := by
  change familyEquiv.symm ((ModuleCentralFamily.pullEquiv F) (familyEquiv b)) = a ↔ _
  rw [Equiv.symm_apply_eq]
  constructor
  · intro eq m
    have w := ModuleCentralFamily.lineator_pull F (familyEquiv b) m
    change μₗ F Z.1 m ≫ F.map (((ModuleCentralFamily.pullEquiv F) (familyEquiv b)).transformation.app m) = _ at w
    rw [eq] at w
    exact w
  · intro w
    apply ModuleCentralFamily.ext
    intro m
    apply F.map_injective
    apply (cancel_epi (μₗ F Z.1 m)).mp
    exact (ModuleCentralFamily.lineator_pull F (familyEquiv b) m).trans (w m).symm

variable {Z : Center C}

theorem centralMapEquiv_precomp {X : Center C} (f : X ⟶ Z) (b : {z : Z.1 ⟶ B // IsCentralMap B Z z}) :
    centralMapEquiv F X ⟨f.f ≫ b.1, precomp f b.2⟩ =
      ⟨f.f ≫ (centralMapEquiv F Z b).1, precomp f (centralMapEquiv F Z b).2⟩ := by
  apply (centralMapEquiv_eq_iff ..).mpr
  intro m
  change μₗ F X.1 m ≫ F.map (operationHom _ (precomp f (centralMapEquiv F Z b).2) m) =
    operationHom _ (precomp f b.2) _
  rw [operationHom_precomp f _ (centralMapEquiv F Z b).2, operationHom_precomp f _ b.2,
    Functor.map_comp, ← μₗ_naturality_left_assoc]
  rw [(centralMapEquiv_eq_iff F b _).mp rfl m]

theorem centralMapEquiv_unit :
    centralMapEquiv F (𝟙_ (Center C)) ⟨η[B], unit_central⟩ = ⟨η[A], unit_central⟩ := by
  apply (centralMapEquiv_eq_iff ..).mpr
  intro m
  rw [operationHom_unit, operationHom_unit]
  exact (μₗ_unitality F m).symm

theorem centralMapEquiv_product {X Y : Center C} (x : {z : X.1 ⟶ B // IsCentralMap B X z})
    (y : {z : Y.1 ⟶ B // IsCentralMap B Y z}) :
    centralMapEquiv F (X ⊗ Y) ⟨product x.1 y.1, product_central x.2 y.2⟩ =
      ⟨product (centralMapEquiv F X x).1 (centralMapEquiv F Y y).1,
        product_central (centralMapEquiv F X x).2 (centralMapEquiv F Y y).2⟩ := by
  apply (centralMapEquiv_eq_iff ..).mpr
  intro m
  rw [operationHom_product _ _ (centralMapEquiv F X x).2 (centralMapEquiv F Y y).2,
    operationHom_product _ _ x.2 y.2, Functor.map_comp, Functor.map_comp]
  erw [μₗ_associativity_assoc F X.1 Y.1 m, ← μₗ_naturality_right_assoc, ← actionHomRight_comp_assoc,
    (centralMapEquiv_eq_iff F y _).mp rfl m, (centralMapEquiv_eq_iff F x _).mp rfl m]

variable (P : FullCenter A) (Q : FullCenter B)

/-- The Yoneda comparison identifies `Hom(Z,Z(B))` with `Hom(Z,Z(A))`. -/
def homMoritaEquiv (Z : Center C) : (Z ⟶ Q.obj) ≃ (Z ⟶ P.obj) :=
  (Q.homEquiv Z).trans ((centralMapEquiv F Z).trans (P.homEquiv Z).symm)

theorem homMoritaEquiv_comp {W Z : Center C} (f : W ⟶ Z) (g : Z ⟶ Q.obj) :
    homMoritaEquiv F P Q W (f ≫ g) = f ≫ homMoritaEquiv F P Q Z g := by
  apply P.hom_ext
  let b := (Q.homEquiv Z) g
  change (P.lift _ _).f ≫ P.map = (f.f ≫ (P.lift _ _).f) ≫ P.map
  rw [P.fac, Category.assoc, P.fac]
  have eq : (Q.homEquiv W) (f ≫ g) = ⟨f.f ≫ b.1, precomp f b.2⟩ := Subtype.ext (Category.assoc ..)
  change (centralMapEquiv F W ((Q.homEquiv W) (f ≫ g))).1 = _
  rw [eq]
  exact congrArg Subtype.val (centralMapEquiv_precomp F f b)

/-- Full centers of algebras with equivalent module categories are isomorphic in `Z(C)`. -/
def moritaIso : Q.obj ≅ P.obj :=
  Yoneda.ext _ _ (fun {Z} => homMoritaEquiv F P Q Z) (fun {Z} => (homMoritaEquiv F P Q Z).symm)
    (fun _ => Equiv.symm_apply_apply ..) (fun _ => Equiv.apply_symm_apply ..) (homMoritaEquiv_comp F P Q)

/-- The comparison takes the universal central map for `B` to the pullback
of its operation along `F`. -/
theorem moritaIso_fac :
    (moritaIso F P Q).hom.f ≫ P.map = (centralMapEquiv F Q.obj ⟨Q.map,Q.central⟩).1 := by
  change (P.lift _ _).f ≫ P.map = _
  rw [P.fac]
  have e : Q.homEquiv Q.obj (𝟙 Q.obj) = ⟨Q.map,Q.central⟩ := Subtype.ext (Category.id_comp _)
  exact congrArg (fun z => (centralMapEquiv F Q.obj z).1) e

instance moritaIso_isMonHom : IsMonHom (moritaIso F P Q).hom where
  one_hom := by
    apply P.hom_ext
    change (η[Q.obj].f ≫ (moritaIso F P Q).hom.f) ≫ P.map = (P.lift _ _).f ≫ P.map
    rw [Category.assoc, moritaIso_fac, P.fac]
    let b := (⟨Q.map,Q.central⟩ : {z // IsCentralMap B Q.obj z})
    have e : (⟨η[Q.obj].f ≫ Q.map, precomp η[Q.obj] Q.central⟩ :
        {z // IsCentralMap B (𝟙_ (Center C)) z}) = ⟨η[B],unit_central⟩ := Subtype.ext (Q.fac ..)
    have n := centralMapEquiv_precomp F η[Q.obj] b
    exact (congrArg Subtype.val n).symm.trans
      (congrArg (fun z => (centralMapEquiv F _ z).1) e |>.trans (congrArg Subtype.val (centralMapEquiv_unit F)))
  mul_hom := by
    apply P.hom_ext
    let f := (moritaIso F P Q).hom
    change (μ[Q.obj].f ≫ f.f) ≫ P.map = ((f.f ⊗ₘ f.f) ≫ (P.lift (Z := P.obj ⊗ P.obj) _ _).f) ≫ P.map
    rw [Category.assoc, Category.assoc, P.fac]
    have m : (f.f ⊗ₘ f.f) ≫ product P.map P.map = product (f.f ≫ P.map) (f.f ≫ P.map) := by
      rw [product, product, ← Category.assoc, tensorHom_comp_tensorHom]
    rw [m]
    let b := (⟨Q.map,Q.central⟩ : {z // IsCentralMap B Q.obj z})
    have e : (⟨μ[Q.obj].f ≫ Q.map, precomp μ[Q.obj] Q.central⟩ :
        {z // IsCentralMap B (Q.obj ⊗ Q.obj) z}) = ⟨product Q.map Q.map, product_central Q.central Q.central⟩ :=
      Subtype.ext (Q.fac ..)
    have n := centralMapEquiv_precomp F μ[Q.obj] b
    rw [show f.f ≫ P.map = _ from moritaIso_fac F P Q]
    exact (congrArg Subtype.val n).symm.trans
      (congrArg (fun z => (centralMapEquiv F _ z).1) e |>.trans (congrArg Subtype.val (centralMapEquiv_product F b b)))

/-- Morita invariance as an isomorphism of commutative algebras in the Drinfeld center. -/
def moritaAlgebraIso : CommMon.mk Q.obj ≅ CommMon.mk P.obj := CommMon.mkIso' (moritaIso F P Q)

open Limits in
/-- Invertible internal bimodules give isomorphic full centers as commutative algebras. -/
theorem algebraIso_of_morita [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (h : AlgebraMoritaEquivalent (Mon.mk A) (Mon.mk B)) :
    Nonempty (CommMon.mk P.obj ≅ CommMon.mk Q.obj) := by
  obtain ⟨E⟩ := (algebraMoritaEquivalent_iff ..).mp h
  exact ⟨(moritaAlgebraIso E.toFunctor P Q).symm⟩

end CatLib.FullCenter
