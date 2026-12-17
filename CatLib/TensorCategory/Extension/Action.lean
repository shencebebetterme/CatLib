/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:46:49 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Unit
public import CatLib.TensorCategory.Equivariantization.Coherence

/-! # Realizing a lift as a braided categorical action

Turn associative comparison maps into Mathlib's `MonoidalLeftAction` for
`Discrete G`, with the original monoidal structures on the action functors.
This gives an action usable directly by equivariantization.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace BraidedAutEquivClass.Representatives.Comparisons
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]
  {G : Type*} [Group G] {ρ : G →* BraidedAutEquivClass k C}
  {R : Representatives ρ} (m : R.Comparisons)

theorem cmp_transport (a b t : G) (p : a*b = t) (X : C) :
    m.cmp a b t p X = (m.iso a b).hom.app X ≫
      eqToHom (congrArg (fun g => (R.F g).obj X) p) := by
  subst t
  simp

namespace Associative
variable {m}

theorem associator_inv (h : m.Associative) (a b c : G) (X : C) :
    eqToHom (congrArg (fun g => (R.F g).obj X) (mul_assoc a b c)) ≫
      (m.iso a (b*c)).inv.app X ≫ (R.F a).map ((m.iso b c).inv.app X) =
    (m.iso (a*b) c).inv.app X ≫ (m.iso a b).inv.app ((R.F c).obj X) := by
  have eq := h.cmp a b c rfl rfl (mul_assoc a b c) rfl X
  rw [cmp_rfl, cmp_rfl, cmp_rfl, m.cmp_transport] at eq
  apply (cancel_epi ((m.iso a b).hom.app ((R.F c).obj X) ≫ (m.iso (a*b) c).hom.app X)).mp
  rw [Category.assoc, ← Category.assoc ((m.iso (a*b) c).hom.app X),
    ← Category.assoc, eq]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, ← Functor.map_comp]
  exact (R.F a).map_id _

set_option maxHeartbeats 600000 in
/-- The action functor of `g` is the very representative `R.F g`, and its
action associator is the inverse of the chosen multiplication map. -/
@[instance_reducible] def action (h : m.Associative) : CategoricalGroupAction G C where
  actionObj a X := (R.F a.as).obj X
  actionHomLeft f X := eqToHom (congrArg (fun g => (R.F g).obj X) (Discrete.eq_of_hom f))
  actionHomRight a {_ _} f := (R.F a.as).map f
  actionAssocIso a b X := ((m.iso a.as b.as).app X).symm
  actionUnitIso X := m.unitIso.app X
  actionHom_def _ _ := rfl
  actionHomRight_id a X := (R.F a.as).map_id X
  id_actionHomLeft _ _ := rfl
  actionHom_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ _ _ _ i j f g
    obtain rfl : a = b := Discrete.eq_of_hom i
    obtain rfl : a = c := Discrete.eq_of_hom j
    change 𝟙 _ ≫ (R.F a).map (f ≫ g) = (𝟙 _ ≫ _) ≫ 𝟙 _ ≫ _
    simp
  actionAssocIso_hom_naturality := by
    rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ ⟨b'⟩ X Y i j f
    obtain rfl : a = a' := Discrete.eq_of_hom i
    obtain rfl : b = b' := Discrete.eq_of_hom j
    change (𝟙 _ ≫ (R.F (a*b)).map f) ≫ _ =
      _ ≫ 𝟙 _ ≫ (R.F a).map (𝟙 _ ≫ (R.F b).map f)
    simp only [Category.id_comp]
    exact (m.iso a b).inv.naturality f
  actionUnitIso_hom_naturality f := (m.unitIso.hom.naturality f).symm
  whiskerLeft_actionHomLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨b'⟩ i X
    obtain rfl : b = b' := Discrete.eq_of_hom i
    change 𝟙 _ = (m.iso a b).inv.app X ≫ (R.F a).map (𝟙 _) ≫ (m.iso a b).hom.app X
    simp
  whiskerRight_actionHomLeft := by
    rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ i X
    obtain rfl : a = a' := Discrete.eq_of_hom i
    change 𝟙 _ = (m.iso a b).inv.app X ≫ 𝟙 _ ≫ (m.iso a b).hom.app X
    simp
  associator_actionHom a b c X := h.associator_inv a.as b.as c.as X
  leftUnitor_actionHom a X := by
    have eq := h.unit_left a.as X
    rw [m.cmp_transport] at eq
    change _ = (m.iso 1 a.as).inv.app X ≫ m.unitIso.hom.app ((R.F a.as).obj X)
    rw [← eq, Iso.inv_hom_id_app_assoc]
  rightUnitor_actionHom a X := by
    have eq := h.unit_right a.as X
    rw [m.cmp_transport] at eq
    change _ = (m.iso a.as 1).inv.app X ≫ (R.F a.as).map (m.unitIso.hom.app X)
    rw [← eq, Iso.inv_hom_id_app_assoc]

/-- The chosen tensor structures and their comparison maps give a tensor action. -/
@[instance_reducible] def tensorAction (h : m.Associative) :
    letI := h.action
    TensorGroupAction k G C :=
  letI := h.action
  { monoidal := fun g => inferInstanceAs (R.F g).Monoidal
    linear := fun g => inferInstanceAs ((R.F g).Linear k)
    mul_monoidal := fun g t => inferInstanceAs (m.iso g t).hom.IsMonoidal
    one_monoidal := inferInstanceAs m.unitIso.hom.IsMonoidal }

/-- The lifted action preserves the given braiding. -/
theorem braidedAction (h : m.Associative) :
    letI := h.action
    letI := h.tensorAction
    IsBraidedGroupAction G C :=
  letI := h.action
  letI := h.tensorAction
  ⟨fun g X Y => Functor.LaxBraided.braided (F := R.F g) X Y⟩

end Associative
end BraidedAutEquivClass.Representatives.Comparisons
end CatLib
