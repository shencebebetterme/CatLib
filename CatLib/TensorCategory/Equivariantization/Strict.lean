/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:27:12 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization

/-! # Strict group actions as coherent actions -/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- A strict action has canonical unit and multiplication comparisons.
Their coherence follows from functoriality of transport along equalities. -/
@[instance_reducible] def ofStrict {G : Type*} [Group G] {C : Type*} [Category* C]
    (F : G → C ⥤ C) (one : F 1 = 𝟭 _) (mul : ∀ g h, F (g*h) = F h ⋙ F g) :
    CategoricalGroupAction G C where
  actionObj a X := (F a.as).obj X
  actionHomLeft f X := eqToHom (congrArg (fun g => (F g).obj X) (Discrete.eq_of_hom f))
  actionHomRight a {_ _} f := (F a.as).map f
  actionAssocIso a b X := eqToIso (congrArg (·.obj X) (mul a.as b.as))
  actionUnitIso X := eqToIso (congrArg (·.obj X) one)
  actionHom_def _ _ := rfl
  actionHomRight_id a X := (F a.as).map_id X
  id_actionHomLeft _ _ := rfl
  actionHom_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ _ _ _ i j f g
    obtain rfl : a = b := Discrete.eq_of_hom i
    obtain rfl : a = c := Discrete.eq_of_hom j
    change 𝟙 _ ≫ (F a).map (f ≫ g) = (𝟙 _ ≫ _) ≫ 𝟙 _ ≫ _
    simp
  actionAssocIso_hom_naturality := by
    rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ ⟨b'⟩ X Y i j f
    obtain rfl : a = a' := Discrete.eq_of_hom i
    obtain rfl : b = b' := Discrete.eq_of_hom j
    change (𝟙 _ ≫ (F (a*b)).map f) ≫ _ =
      _ ≫ 𝟙 _ ≫ (F a).map (𝟙 _ ≫ (F b).map f)
    simp only [Category.id_comp]
    simpa only [eqToHom_app] using! (eqToHom (mul a b)).naturality f
  actionUnitIso_hom_naturality f := by simpa only [eqToHom_app] using! ((eqToHom one).naturality f).symm
  whiskerLeft_actionHomLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨b'⟩ i X
    obtain rfl : b = b' := Discrete.eq_of_hom i
    change 𝟙 _ = _ ≫ (F a).map (𝟙 _) ≫ _
    simp
  whiskerRight_actionHomLeft := by
    rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ i X
    obtain rfl : a = a' := Discrete.eq_of_hom i
    change 𝟙 _ = _ ≫ 𝟙 _ ≫ _
    simp
  associator_actionHom a b c X := by
    simp only [eqToIso.hom,eqToHom_map,eqToHom_trans]
  leftUnitor_actionHom a X := by simp only [eqToIso.hom,eqToHom_trans]
  rightUnitor_actionHom a X := by simp only [eqToIso.hom,eqToHom_map,eqToHom_trans]


variable {G : Type*} [Group G] {C : Type*} [Category* C]
    (F : G → C ⥤ C) (one : F 1 = 𝟭 _) (mul : ∀ g h, F (g*h) = F h ⋙ F g)

theorem ofStrict_mulIso (g h : G) :
    letI := ofStrict F one mul
    (mulIso C g h).hom = eqToHom (mul g h).symm := by
  let := ofStrict F one mul
  apply NatTrans.ext
  funext X
  rw [eqToHom_app]
  rfl

theorem ofStrict_oneIso :
    letI := ofStrict F one mul
    (oneIso G C).hom = eqToHom one := by
  let := ofStrict F one mul
  apply NatTrans.ext
  funext X
  rw [eqToHom_app]
  rfl

end CatLib.CategoricalGroupAction
