/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:18:57 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.StrictComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Free equivariant objects by coproducts of translates

Only coproducts indexed by the acting group are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.OrbitCoproduct
open CategoryTheory Limits CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
variable {G : Type*} [Group G] {C : Type*} [Category* C] [CategoricalGroupAction G C]
    [HasCoproductsOfShape G C]

abbrev family (G : Type*) [Group G] [CategoricalGroupAction G C] (X : C) : G → C :=
  fun g => (act C g).obj X

def shift (X : C) (g : G) :
    (act C g).obj (∐ family G X) ≅ ∐ family G X :=
  PreservesCoproduct.iso (act C g) (family G X) ≪≫
    Sigma.whiskerEquiv (Equiv.mulLeft g) (fun l => ((mulIso C g l).app X).symm)

@[reassoc] theorem inclusion_shift (X : C) (g l : G) :
    (act C g).map (Sigma.ι (family G X) l) ≫ (shift X g).hom =
      (mulIso C g l).hom.app X ≫ Sigma.ι (family G X) (g*l) := by
  rw [shift,Iso.trans_hom,← Category.assoc]
  have e : (act C g).map (Sigma.ι (family G X) l) ≫ (PreservesCoproduct.iso (act C g) (family G X)).hom =
      Sigma.ι (fun j => (act C g).obj (family G X j)) l := by
    apply (cancel_mono (PreservesCoproduct.iso (act C g) (family G X)).inv).mp
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,PreservesCoproduct.inv_hom]
    simp
  rw [e,Sigma.whiskerEquiv_hom]
  simp [Sigma.map']

omit [Group G] [CategoricalGroupAction G C] in
theorem ext_shift (F : C ⥤ C) [F.IsEquivalence] (V : G → C)
    {Y : C} {p q : F.obj (∐ V) ⟶ Y}
    (h : ∀ i, F.map (Sigma.ι V i) ≫ p = F.map (Sigma.ι V i) ≫ q) : p = q :=
  (isColimitOfPreserves F (coproductIsCoproduct V)).hom_ext fun j => h j.as

def free (G : Type*) [Group G] [CategoricalGroupAction G C] [HasCoproductsOfShape G C]
    (X : C) : EquivariantObject G C where
  obj := ∐ family G X
  u := shift X
  mul g l := by
    apply ext_shift (act C l ⋙ act C g) (family G X)
    intro i
    rw [(mulIso C g l).hom.naturality_assoc,inclusion_shift,Functor.comp_map,
      ← Category.assoc,← Functor.map_comp,inclusion_shift,Functor.map_comp,
      Category.assoc,inclusion_shift,mulIso_assoc_assoc,
      CategoricalGroupAction.eqToHom_comp (mul_assoc g l i) (Sigma.ι (family G X))]

def unit (G : Type*) [Group G] [CategoricalGroupAction G C] [HasCoproductsOfShape G C]
    (X : C) : X ⟶ ∐ family G X :=
  (oneIso G C).inv.app X ≫ Sigma.ι (family G X) 1

@[reassoc] theorem unit_shift (X : C) (g : G) :
    (act C g).map (unit G X) ≫ (shift X g).hom = Sigma.ι (family G X) g := by
  apply (cancel_epi ((act C g).map ((oneIso G C).hom.app X))).mp
  rw [← Category.assoc,← Functor.map_comp,unit,Iso.hom_inv_id_app_assoc,inclusion_shift,
    map_oneIso,Category.assoc,CategoricalGroupAction.eqToHom_comp (mul_one g) (Sigma.ι (family G X))]

def homEquiv (X : C) (Y : EquivariantObject G C) :
    (free G X ⟶ Y) ≃ (X ⟶ (forget G C).obj Y) where
  toFun f := unit G X ≫ f.hom
  invFun f :=
    { hom := Sigma.desc (f := family G X) (fun g => (act C g).map f ≫ (Y.u g).hom)
      comm g := by
        apply ext_shift (act C g) (family G X)
        intro l
        change _ ≫ (shift X g).hom ≫ _ = _
        rw [inclusion_shift_assoc,Sigma.ι_comp_desc,← Category.assoc ((act C g).map _)
          ((act C g).map _),← Functor.map_comp,Sigma.ι_comp_desc,Functor.map_comp,Category.assoc,Y.mul]
        exact ((mulIso C g l).hom.naturality_assoc f _).symm }
  left_inv f := by
    apply Hom.ext
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc,Functor.map_comp,Category.assoc,← f.comm]
    change _ ≫ (shift X i).hom ≫ _ = _
    rw [unit_shift_assoc]
  right_inv f := by
    dsimp only
    erw [unit,Category.assoc,Sigma.ι_comp_desc,u_one,(oneIso G C).hom.naturality f,
      Iso.inv_hom_id_app_assoc]
    rfl

variable (G C) in
/-- Orbit coproduct induction, constructed from its natural Hom equivalence. -/
def induction := Adjunction.leftAdjointOfEquiv (G := forget G C) (homEquiv (G := G))
    (fun _ _ _ _ _ => (Category.assoc ..).symm)

variable (G C) in
def adjunction : induction G C ⊣ forget G C :=
  Adjunction.adjunctionOfEquivLeft (G := forget G C) (homEquiv (G := G))
    (fun _ _ _ _ _ => (Category.assoc ..).symm)

variable (G C) in
/-- Chen's Lemma 4.3 for arbitrary coherent actions with orbit coproducts. -/
theorem strictly_monadic :
    ∃ (L : C ⥤ EquivariantObject G C) (adj : L ⊣ forget G C),
      Function.Bijective (Monad.comparison adj).obj ∧
      (Monad.comparison adj).Full ∧ (Monad.comparison adj).Faithful := by
  exact ⟨_,adjunction G C,strict_comparison (adjunction G C)⟩

end CatLib.EquivariantObject.OrbitCoproduct
