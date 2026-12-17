/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:19:11 +08:00
-/
module

public import CatLib.TensorCategory.Extension.ComparisonClasses

/-! # Isomorphisms of lifts of an outer braided action

The action functors of two lifts need not agree. An isomorphism consists
of monoidal natural isomorphisms `u_g : S_g ≅ T_g` intertwining the maps
`S_g S_h ≅ S_{gh}` and `T_g T_h ≅ T_{gh}`. The unit equation follows
from the multiplication square. In particular these are isomorphisms
of actual categorical actions on the fixed underlying category.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] {G : Type*} [Group G]
  {ρ : G →* BraidedAutEquivClass k C}

namespace Representatives.Change
variable {R S T : Representatives ρ}

/-- The identity change of representative functors. -/
def refl (R : Representatives ρ) : R.Change R where
  iso g := Iso.refl (R.F g)
  monoidal g := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (R.F g)))

/-- Invert the family `u_g : R_g ≅ S_g` pointwise. -/
def symm (u : R.Change S) : S.Change R where
  iso g := (u.iso g).symm
  monoidal g := inferInstanceAs (u.iso g).inv.IsMonoidal

/-- Compose changes of representative by `(v ∘ u)_g = v_g ∘ u_g`. -/
def trans (u : R.Change S) (v : S.Change T) : R.Change T where
  iso g := u.iso g ≪≫ v.iso g
  monoidal g := inferInstanceAs ((u.iso g).hom ≫ (v.iso g).hom).IsMonoidal

/-- The multiplication square for a change of representative functors. -/
def Square (u : R.Change S) (m : R.Comparisons) (n : S.Comparisons) : Prop :=
  ∀ a b X, (m.iso a b).hom.app X ≫ (u.iso (a*b)).hom.app X =
    (u.iso a).hom.app ((R.F b).obj X) ≫ (S.F a).map ((u.iso b).hom.app X) ≫ (n.iso a b).hom.app X

theorem square_refl (m : R.Comparisons) : (refl R).Square m m := by
  intro a b X
  simp [refl]

/-- Pulling back comparisons makes the given change into an intertwiner. -/
theorem square_pull (u : R.Change S) (n : S.Comparisons) : u.Square (u.pull n) n := by
  intro a b X
  simpa only [Comparisons.cmp_rfl] using u.pull_cmp n a b _ rfl X

variable {m : R.Comparisons} {n : S.Comparisons} {p : T.Comparisons}
  {u : R.Change S} {v : S.Change T}

theorem Square.symm (h : u.Square m n) : u.symm.Square n m := by
  intro a b X
  apply (cancel_mono ((u.iso (a*b)).hom.app X)).mp
  simp only [Change.symm, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [h a b X, (u.iso a).hom.naturality_assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, (S.F a).map_id, Category.id_comp]

theorem Square.trans (h : u.Square m n) (j : v.Square n p) :
    (u.trans v).Square m p := by
  intro a b X
  simp only [Change.trans, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, j, (v.iso a).hom.naturality_assoc]

theorem Square.cmp (h : u.Square m n) (a b t : G) (e : a*b = t) (X : C) :
    m.cmp a b t e X ≫ (u.iso t).hom.app X =
      (u.iso a).hom.app ((R.F b).obj X) ≫ (S.F a).map ((u.iso b).hom.app X) ≫ n.cmp a b t e X := by
  subst t
  rw [Comparisons.cmp_rfl, Comparisons.cmp_rfl]
  exact h a b X

/-- For associative comparisons the square at `(1,1)` forces the unit square. -/
theorem Square.unit (h : u.Square m n) (hm : m.Associative) (hn : n.Associative)
    (X : C) : (u.iso 1).hom.app X ≫ n.unitIso.hom.app X = m.unitIso.hom.app X := by
  have special (Y : C) : (u.iso 1).hom.app ((R.F 1).obj Y) ≫ n.unitIso.hom.app ((R.F 1).obj Y) =
      m.unitIso.hom.app ((R.F 1).obj Y) := by
    have eq := h.cmp 1 1 1 (one_mul 1) Y
    rw [hm.unit_left, hn.unit_left, n.unitIso.hom.naturality, Functor.id_map,
      ← Category.assoc] at eq
    exact (cancel_mono ((u.iso 1).hom.app Y)).mp eq.symm
  let w := (u.iso 1).hom ≫ n.unitIso.hom
  let f : (R.F 1).obj X ⟶ X := m.unitIso.hom.app X
  apply (cancel_epi ((R.F 1).map f)).mp
  change _ ≫ w.app X = _
  rw [w.naturality f, m.unitIso.hom.naturality f]
  exact congrArg (· ≫ (𝟭 C).map f) (special X)

end Representatives.Change

namespace Lift

/-- The unit isomorphism of the given categorical action. -/
def unitIso (L : Lift ρ) : L.representatives.F 1 ≅ 𝟭 C :=
  letI := L.action
  CategoricalGroupAction.oneIso G C

/-- Recovering the unit from multiplication gives the original action unitor. -/
theorem comparisons_unitIso (L : Lift ρ) : L.comparisons.unitIso = L.unitIso := by
  apply Iso.ext
  ext X
  apply (L.representatives.F 1).map_injective
  rw [L.comparisons.map_unitIso, L.comparisons.cmp_transport]
  let := L.action
  exact (CategoricalGroupAction.map_oneIso (1 : G) X).symm

/-- Isomorphism of lifts with possibly different action functors. The
underlying comparison is a family of monoidal natural isomorphisms. -/
def Isomorphic (L M : Lift ρ) : Prop :=
  ∃ u : L.representatives.Change M.representatives, u.Square L.comparisons M.comparisons

/-- Equivalent formulation including the unit square for the actual actions. -/
theorem isomorphic_iff (L M : Lift ρ) :
    L.Isomorphic M ↔ ∃ u : L.representatives.Change M.representatives,
      u.Square L.comparisons M.comparisons ∧
        ∀ X, (u.iso 1).hom.app X ≫ M.unitIso.hom.app X = L.unitIso.hom.app X := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,h,?_⟩
    rw [← L.comparisons_unitIso, ← M.comparisons_unitIso]
    exact h.unit L.associative M.associative
  · rintro ⟨u,h,_⟩
    exact ⟨u,h⟩

/-- Isomorphism of categorical lifts is an equivalence relation. -/
def isomorphism (ρ : G →* BraidedAutEquivClass k C) : Setoid (Lift ρ) where
  r := Isomorphic
  iseqv := {
    refl L := ⟨_,Representatives.Change.square_refl L.comparisons⟩
    symm := by rintro _ _ ⟨u,h⟩; exact ⟨u.symm,h.symm⟩
    trans := by rintro _ _ _ ⟨u,h⟩ ⟨v,j⟩; exact ⟨u.trans v,h.trans j⟩ }

end Lift
end CatLib.BraidedAutEquivClass
