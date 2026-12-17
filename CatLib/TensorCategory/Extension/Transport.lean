/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:43:44 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Gauge

/-! # Independence of the chosen action functors

Transporting the pairwise comparison maps by monoidal isomorphisms
`u_g : S_g ≅ T_g` preserves the obstruction cochain itself. Together with
the two-cochain calculation this removes both choices from `O₃`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace BraidedAutEquivClass.Representatives
variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]
  {G : Type*} [Group G] {ρ : G →* BraidedAutEquivClass k C}
  (S R : Representatives ρ)

/-- A componentwise monoidal change of representatives, with no compatibility
required with a choice of multiplication maps. -/
structure Change where
  iso (g : G) : S.F g ≅ R.F g
  [monoidal (g : G) : (iso g).hom.IsMonoidal]

attribute [instance] Change.monoidal

/-- Representatives of the same outer action differ by monoidal isomorphisms. -/
def change : S.Change R := by
  have h (g : G) : (S.T g).Isomorphic (R.T g) :=
    of_eq_iff.mp ((S.represents g).trans (R.represents g).symm)
  exact { iso := fun g => (h g).choose, monoidal := fun g => (h g).choose_spec }

namespace Change

variable {S R} (u : S.Change R) (m : R.Comparisons)

/-- Conjugate a system of comparison maps by the chosen `u_g`. -/
def pull : S.Comparisons where
  iso a b := Functor.isoWhiskerLeft (S.F b) (u.iso a) ≪≫
    Functor.isoWhiskerRight (u.iso b) (R.F a) ≪≫ m.iso a b ≪≫ (u.iso (a*b)).symm
  monoidal a b := inferInstanceAs ((Functor.whiskerLeft (S.F b) (u.iso a).hom ≫
    Functor.whiskerRight (u.iso b).hom (R.F a) ≫ (m.iso a b).hom ≫ (u.iso (a*b)).inv).IsMonoidal)

/-- The transported comparison is characterized by its commuting square. -/
@[reassoc] theorem pull_cmp (a b t : G) (p : a*b = t) (X : C) :
    (u.pull m).cmp a b t p X ≫ (u.iso t).hom.app X =
      (u.iso a).hom.app ((S.F b).obj X) ≫ (R.F a).map ((u.iso b).hom.app X) ≫ m.cmp a b t p X := by
  subst t
  rw [Comparisons.cmp_rfl, Comparisons.cmp_rfl]
  simp only [pull, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  rfl

set_option maxHeartbeats 600000 in
/-- The defects of the original and the transported comparisons agree as elements
of `Aut⊗(𝟭 C)`, even before passing to cohomology. -/
theorem pull_defect (a b c : G) : (u.pull m).defect a b c = m.defect a b c := by
  let t := a*(b*c)
  let n := u.pull m
  apply TensorIdentityAut.ext_of_equivalence (R.T t).equiv
  intro X
  let w := (u.iso a).hom.app ((S.F b).obj ((S.F c).obj X)) ≫
    (R.F a).map ((u.iso b).hom.app ((S.F c).obj X)) ≫
    (R.F a).map ((R.F b).map ((u.iso c).hom.app X))
  let l := n.cmp a b _ rfl ((S.F c).obj X) ≫ n.cmp (a*b) c t (mul_assoc a b c) X
  let r := (S.F a).map (n.cmp b c _ rfl X) ≫ n.cmp a (b*c) t rfl X
  let z := (R.F a).map (m.cmp b c _ rfl X) ≫ m.cmp a (b*c) t rfl X
  have hl : l ≫ (u.iso t).hom.app X =
      w ≫ z ≫ (m.defect a b c).app ((R.F t).obj X) := by
    dsimp only [l, n, w, z]
    rw [Category.assoc, u.pull_cmp, u.pull_cmp_assoc,
      ← m.cmp_naturality_assoc a b (a*b) rfl,
      m.defect_eq a b c rfl rfl (mul_assoc a b c) rfl]
    simp only [Category.assoc]
    rfl
  have hr : r ≫ (u.iso t).hom.app X = w ≫ z := by
    dsimp only [r, n, w, z]
    rw [Category.assoc, u.pull_cmp, (u.iso a).hom.naturality_assoc,
      ← Functor.map_comp_assoc, u.pull_cmp, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
  have eq : l = r ≫ (n.defect a b c).app ((S.F t).obj X) := by
    dsimp only [l, r]
    rw [n.defect_eq a b c rfl rfl (mul_assoc a b c) rfl, Category.assoc]
  rw [eq, Category.assoc, ← (n.defect a b c).naturality ((u.iso t).hom.app X),
    ← Category.assoc, hr, Category.assoc] at hl
  exact (cancel_epi z).mp ((cancel_epi w).mp hl)

end Change
end BraidedAutEquivClass.Representatives
end CatLib
