/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:19:32 +08:00
-/
module

public import CatLib.FusionCategory.BraidedAutAction
public import CatLib.TensorCategory.Extension.LiftIsomorphism
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Categorical actions as functors into braided autoequivalences

An outer action specifies the component in which each group element must
land. A monoidal lift is the same data, up to isomorphism, as a categorical
action with these prescribed components. The order of tensor factors puts
the action of the rightmost group element first.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
variable {k : Type*} [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] {ρ : G →* BraidedAutEquivClass k C}

namespace BraidedAut

omit [Group G] in
/-- Evaluating a transport of the group index is ordinary equality transport. -/
theorem action_map_discrete (F : Discrete G ⥤ BraidedAut k C) {a b : G}
    (f : Discrete.mk a ⟶ Discrete.mk b) (p : a = b) (X : C) :
    ((action F).map f).app X =
      eqToHom (congrArg (fun g => ((action F).obj (Discrete.mk g)).obj X) p) := by
  subst b
  rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]
  rfl

variable (F : Discrete G ⥤ BraidedAut k C) [F.Monoidal]
    (h : ∀ g, cls (F.obj (Discrete.mk g)) = ρ g)

/-- The representatives furnished by the values of the functor. -/
def representatives : Representatives ρ :=
  ⟨fun g => toLinear (F.obj (Discrete.mk g)), h⟩

/-- Read the tensorator as a family of comparison isomorphisms. -/
def comparisons : (representatives F h).Comparisons where
  iso a b := actionMul F (Discrete.mk a) (Discrete.mk b)
  monoidal a b := inferInstanceAs
    (actionMul F (Discrete.mk a) (Discrete.mk b)).hom.IsMonoidal

theorem associative : (comparisons F h).Associative := by
  intro a b c
  apply Iso.ext
  ext X
  let R := representatives F h
  let m := comparisons F h
  change (m.iso a b).hom.app ((R.F c).obj X) ≫ m.cmp (a*b) c _ (mul_assoc a b c) X =
    𝟙 _ ≫ (R.F a).map ((m.iso b c).hom.app X) ≫ (m.iso a (b*c)).hom.app X
  rw [m.cmp_transport, Category.id_comp]
  have t := actionMul_assoc F (Discrete.mk a) (Discrete.mk b) (Discrete.mk c) X
  rw [action_map_discrete F _ (mul_assoc a b c)] at t
  exact t

/-- Every monoidal realization of the classes determines a braided action. -/
def toLift : Lift ρ := (associative F h).lift

/-- A monoidal natural isomorphism, regarded as an arrow in the groupoid. -/
def isoOfMonoidal {A B : BraidedAut k C}
    (e : (forget k C).obj A ≅ (forget k C).obj B) [e.hom.IsMonoidal] : A ≅ B :=
  (mopFunctor _).mapIso (BraidedEquivalenceGroupoid.isoMk
    (F := A.unmop) (G := B.unmop) e (inferInstanceAs e.hom.IsMonoidal))

end BraidedAut

namespace BraidedAutEquivClass.Lift
open BraidedAut
variable (L : Lift ρ)

/-- The functor representing a categorical action in the braided automorphism groupoid. -/
def braidedFunctor : Discrete G ⥤ BraidedAut k C :=
  Discrete.functor fun g => ofLinear (L.representatives.T g)

theorem braidedFunctor_cls (g : G) :
    cls (L.braidedFunctor.obj (Discrete.mk g)) = ρ g :=
  (cls_ofLinear _).trans (L.representatives.represents g)

def actionTensorator (a b : Discrete G) :
    L.braidedFunctor.obj a ⊗ L.braidedFunctor.obj b ≅ L.braidedFunctor.obj (a ⊗ b) :=
  isoOfMonoidal (L.comparisons.iso a.as b.as)

def actionUnitor : 𝟙_ (BraidedAut k C) ≅ L.braidedFunctor.obj (𝟙_ (Discrete G)) :=
  letI : L.comparisons.unitIso.symm.hom.IsMonoidal := inferInstanceAs L.comparisons.unitIso.inv.IsMonoidal
  isoOfMonoidal L.comparisons.unitIso.symm

instance braidedFunctor_monoidal : L.braidedFunctor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := L.actionUnitor
  μIso := L.actionTensorator
  μIso_hom_natural_left := by
    rintro ⟨a⟩ ⟨b⟩ i j
    obtain rfl : a = b := Discrete.eq_of_hom i
    rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id, id_whiskerRight, id_whiskerRight,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  μIso_hom_natural_right := by
    rintro ⟨a⟩ ⟨b⟩ j i
    obtain rfl : a = b := Discrete.eq_of_hom i
    rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id, whiskerLeft_id, whiskerLeft_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  associativity := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    apply (forget k C).map_injective
    ext X
    let m := L.comparisons
    let R := L.representatives
    change (m.iso a b).hom.app ((R.F c).obj X) ≫ (m.iso (a*b) c).hom.app X ≫
      ((BraidedAut.action L.braidedFunctor).map (α_ (Discrete.mk a) (Discrete.mk b) (Discrete.mk c)).hom).app X =
      𝟙 _ ≫ (R.F a).map ((m.iso b c).hom.app X) ≫ (m.iso a (b*c)).hom.app X
    rw [action_map_discrete L.braidedFunctor _ (mul_assoc a b c)]
    have t := L.associative.cmp a b c rfl rfl (mul_assoc a b c) rfl X
    rw [m.cmp_rfl, m.cmp_rfl, m.cmp_rfl, m.cmp_transport] at t
    rw [Category.id_comp]
    exact t
  left_unitality := by
    rintro ⟨a⟩
    apply (forget k C).map_injective
    ext X
    let m := L.comparisons
    let R := L.representatives
    change 𝟙 _ = m.unitIso.inv.app ((R.F a).obj X) ≫ (m.iso 1 a).hom.app X ≫
      ((BraidedAut.action L.braidedFunctor).map (λ_ (Discrete.mk a)).hom).app X
    rw [action_map_discrete L.braidedFunctor _ (one_mul a)]
    have t := L.associative.unit_left a X
    rw [m.cmp_transport] at t
    exact ((congrArg (fun f => m.unitIso.inv.app ((R.F a).obj X) ≫ f) t).trans
      (m.unitIso.inv_hom_id_app _)).symm
  right_unitality := by
    rintro ⟨a⟩
    apply (forget k C).map_injective
    ext X
    let m := L.comparisons
    let R := L.representatives
    change 𝟙 _ = (R.F a).map (m.unitIso.inv.app X) ≫ (m.iso a 1).hom.app X ≫
      ((BraidedAut.action L.braidedFunctor).map (ρ_ (Discrete.mk a)).hom).app X
    rw [action_map_discrete L.braidedFunctor _ (mul_one a)]
    have t := L.associative.unit_right a X
    rw [m.cmp_transport] at t
    exact ((congrArg (fun f => (R.F a).map (m.unitIso.inv.app X) ≫ f) t).trans (by
      rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id])).symm }

/-- Recovering a lift leaves all the multiplication maps unchanged. -/
theorem isomorphic_toLift :
    L.Isomorphic (toLift L.braidedFunctor L.braidedFunctor_cls) := by
  let S := toLift L.braidedFunctor L.braidedFunctor_cls
  let j : L.representatives.Change S.representatives :=
    { iso := fun g => Iso.refl (L.representatives.F g)
      monoidal := fun g => inferInstanceAs (NatTrans.IsMonoidal (𝟙 (L.representatives.F g))) }
  refine ⟨j, fun a b X => ?_⟩
  change (L.comparisons.iso a b).hom.app X ≫ 𝟙 _ =
    𝟙 _ ≫ (L.representatives.F a).map (𝟙 _) ≫ (L.comparisons.iso a b).hom.app X
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.id_comp]

end BraidedAutEquivClass.Lift

namespace BraidedAut

variable {F D : Discrete G ⥤ BraidedAut k C} [F.Monoidal] [D.Monoidal]
    (h : ∀ g, cls (F.obj (Discrete.mk g)) = ρ g)
    (d : ∀ g, cls (D.obj (Discrete.mk g)) = ρ g)

/-- The change of the action functors induced by objectwise isomorphisms. -/
def actionChange (i : F ≅ D) :
    (toLift F h).representatives.Change (toLift D d).representatives where
  iso g := (forget k C).mapIso (i.app (Discrete.mk g))
  monoidal g := inferInstanceAs ((forget k C).map (i.hom.app (Discrete.mk g))).IsMonoidal

/-- Lift the objectwise monoidal transformations to the braided automorphism groupoid. -/
def changeIso (v : (toLift F h).representatives.Change (toLift D d).representatives) :
    F ≅ D :=
  Discrete.natIso fun g => isoOfMonoidal (v.iso g.as)

/-- The equivalence relation on categorical actions is exactly monoidal
isomorphism of the corresponding functors out of the discrete group. -/
theorem toLift_isomorphic_iff :
    (toLift F h).Isomorphic (toLift D d) ↔ MonoidallyIsomorphic F D := by
  constructor
  · rintro ⟨v,hv⟩
    let i := changeIso h d v
    refine ⟨i,isMonoidal_of_tensor i.hom ?_⟩
    rintro ⟨a⟩ ⟨b⟩
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    apply (forget k C).map_injective
    ext X
    exact hv a b X
  · rintro ⟨i,hi⟩
    refine ⟨actionChange h d i, fun a b X => ?_⟩
    have w := hi.tensor (Discrete.mk a) (Discrete.mk b)
    rw [MonoidalCategory.tensorHom_def, Category.assoc] at w
    exact NatTrans.congr_app (congrArg (forget k C).map w) X

end BraidedAut
end CatLib
