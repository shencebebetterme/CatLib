/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:57:53 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.GaugingClasses
public import CatLib.TensorCategory.Crossed.Reindex

/-! # Undoing the relabelling of a crossed category

The comparison is the identity on the underlying tensor category. Its
lineators are induced by the cancellation of the two group isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory CategoricalGroupAction CrossedBraiding MonoidalLeftAction
open Functor.LaxMonoidal Functor.LaxLeftLinear
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

universe v w u
variable {k : Type u} [Field k] [IsAlgClosed k] {G H : Type*} [Group G] [Group H]

namespace Gauging.Crossed

variable (X : Gauging.Crossed.{v,w} k G) (e : H ≃* G)

/-- Relabel the grading, tensor action and crossed braiding together. -/
def reindex : Gauging.Crossed.{v,w} k H where
  carrier := X.carrier
  action := restrict e.toMonoidHom X.carrier
  tensorAction := restrictTensor e.toMonoidHom X.carrier k
  grading := X.grading.reindex e
  crossing := X.crossing.reindex e

private theorem reindex_mul (a b : H) :
    mulIso (X.reindex e).carrier a b =
      mulIso X.carrier (e a) (e b) ≪≫ eqToIso (congrArg (act X.carrier) (e.map_mul a b).symm) :=
  restrict_mulIso e.toMonoidHom X.carrier a b

private theorem reindex_one :
    oneIso H (X.reindex e).carrier =
      eqToIso (congrArg (act X.carrier) e.map_one) ≪≫ oneIso G X.carrier :=
  restrict_oneIso e.toMonoidHom X.carrier

private theorem mul_congr {g h a b : G} (p : a = g) (q : b = h) (Z : X.carrier) :
    (eqToHom (congrArg (act X.carrier) (congrArg₂ (· * ·) p q))).app Z ≫
      (mulIso X.carrier g h).inv.app Z =
    (mulIso X.carrier a b).inv.app Z ≫
      (act X.carrier a).map ((eqToHom (congrArg (act X.carrier) q)).app Z) ≫
      (eqToHom (congrArg (act X.carrier) p)).app ((act X.carrier h).obj Z) := by
  subst a b
  simp

local notation "W" => (reindex (reindex X e) e.symm)
local notation "L" => (fun g => eqToHom (congrArg (act X.carrier) (e.apply_symm_apply g)))

theorem roundtrip_mul (g h : G) (Z : X.carrier) :
    ((L) (g*h)).app Z ≫ (mulIso X.carrier g h).inv.app Z =
    (mulIso (W).carrier g h).inv.app Z ≫
      (act (W).carrier g).map (((L) h).app Z) ≫
      ((L) g).app ((act X.carrier h).obj Z) := by
  rw [reindex_mul, reindex_mul]
  simp only [Iso.trans_inv, eqToIso.inv, NatTrans.comp_app, Category.assoc]
  erw [← X.mul_congr (e.apply_symm_apply g) (e.apply_symm_apply h) Z]
  simp only [eqToHom_app,eqToHom_trans_assoc]

theorem roundtrip_one (Z : X.carrier) :
    (oneIso G (W).carrier).hom.app Z = ((L) 1).app Z ≫ (oneIso G X.carrier).hom.app Z := by
  rw [reindex_one, reindex_one]
  simp only [Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app, eqToHom_trans_assoc]

/-- The equivariant structure of the identity accounts for both restrictions. -/
def reindexSymmEquivalence : ModuleEquivalence (Discrete G) X.carrier (W).carrier := by
  let F : X.carrier ⥤ (W).carrier := 𝟭 _
  letI : F.LaxLeftLinear (Discrete G) := {
    μₗ g Z := ((L) g.as).app Z
    μₗ_naturality_left := by
      rintro ⟨g⟩ ⟨h⟩ f Z
      obtain rfl : g = h := Discrete.eq_of_hom f
      rw [Subsingleton.elim f (𝟙 _), id_actionHomLeft, id_actionHomLeft,
        F.map_id, Category.id_comp, Category.comp_id]
    μₗ_naturality_right g _ _ f := ((L) g.as).naturality f
    μₗ_associativity g h Z := X.roundtrip_mul e g.as h.as Z
    μₗ_unitality Z := X.roundtrip_one e Z }
  letI (g : Discrete G) (Z : X.carrier) : IsIso (μₗ F g Z) :=
    inferInstanceAs (IsIso (((L) g.as).app Z))
  exact { toFunctor := F, linear := ModuleInternalHom.leftLinearOfIsIso F,
          isEquivalence := inferInstanceAs (𝟭 X.carrier).IsEquivalence }

/-- Reindexing first by an isomorphism and then by its inverse gives a
crossed equivalence with identity underlying tensor functor. -/
def reindexSymm : CrossedEquivalence X.crossing (W).crossing := by
  let mon : (X.reindexSymmEquivalence e).toFunctor.Monoidal := inferInstanceAs (𝟭 X.carrier).Monoidal
  refine {
    equiv := X.reindexSymmEquivalence e
    kLinear := inferInstanceAs ((𝟭 X.carrier).Linear k)
    additive := inferInstanceAs (𝟭 X.carrier).Additive
    monoidal := mon
    lineator := ?_
    component := ?_
    cross := ?_ }
  · intro g
    let := act_eq_monoidal X.carrier (e.apply_symm_apply g)
    constructor
    · change (ε (act X.carrier (e (e.symm g))) ≫ (act X.carrier (e (e.symm g))).map (𝟙 _)) ≫
        ((L) g).app _ = 𝟙 _ ≫ ε (act X.carrier g)
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, NatTrans.IsMonoidal.unit]
    · intro A B
      change (μ (act X.carrier (e (e.symm g))) A B ≫ (act X.carrier (e (e.symm g))).map (𝟙 _)) ≫
        ((L) g).app _ = (((L) g).app A ⊗ₘ ((L) g).app B) ≫ 𝟙 _ ≫ μ (act X.carrier g) A B
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, NatTrans.IsMonoidal.tensor]
  · intro A g h
    change ((X.grading.reindex e).reindex e.symm).component k _ g A
    rw [FusionGrading.reindex_symm]
    exact h
  · intro A g h B
    have p : X.grading.component k _ (e (e.symm g)) A := by rw [e.apply_symm_apply]; exact h
    change 𝟙 _ ≫ (X.crossing.cross h B).hom =
      (X.crossing.cross p B).hom ≫ ((L) g).app B ▷ A ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, X.crossing.cross_congr (e.apply_symm_apply g) p h]

end Gauging.Crossed
end CatLib
