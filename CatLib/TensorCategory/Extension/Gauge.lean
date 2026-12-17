/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:42:19 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Cocycle

/-! # Changing the pairwise multiplication maps

For fixed representatives, two multiplication systems differ by a
two-cochain in `Aut⊗(𝟭 C)`. Changing the system by `j` changes the
associativity defect by the inverse of `δj`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace BraidedAutEquivClass.Representatives.Comparisons
variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]
  {G : Type*} [Group G] {ρ : G →* BraidedAutEquivClass k C}
  {R : Representatives ρ} (m : R.Comparisons)

/-- Postcompose a tensor autoequivalence by a tensor automorphism of the identity. -/
def post (g : G) (s : TensorIdentityAut C) : R.F g ≅ R.F g :=
  (R.F g).rightUnitor.symm ≪≫ Functor.isoWhiskerLeft (R.F g) s.val.asIso ≪≫ (R.F g).rightUnitor

instance (g : G) (s : TensorIdentityAut C) : (post (R := R) g s).hom.IsMonoidal :=
  inferInstanceAs (((R.F g).rightUnitor.inv ≫ Functor.whiskerLeft (R.F g) s.val.asIso.hom ≫
    (R.F g).rightUnitor.hom).IsMonoidal)

/-- Twist the pairwise comparisons by an arbitrary two-cochain. -/
def twist (j : G → G → TensorIdentityAut C) : R.Comparisons where
  iso a b := m.iso a b ≪≫ post (R := R) (a*b) (j a b)
  monoidal a b := inferInstanceAs (((m.iso a b).hom ≫ (post (R := R) (a*b) (j a b)).hom).IsMonoidal)

/-- The two-cochain comparing `m` and `n`. -/
def ratio (n : R.Comparisons) (a b : G) : TensorIdentityAut C :=
  TensorIdentityAut.difference (R.T (a*b)).equiv (n.iso a b) (m.iso a b)

/-- Record the actual effect of a change of comparison on every object. -/
def Related (n : R.Comparisons) (j : G → G → TensorIdentityAut C) : Prop :=
  ∀ a b X, (n.iso a b).hom.app X = (m.iso a b).hom.app X ≫ (j a b).app ((R.F (a*b)).obj X)

theorem related_twist (j : G → G → TensorIdentityAut C) : m.Related (m.twist j) j := by
  intro a b X
  change (m.iso a b).hom.app X ≫ 𝟙 _ ≫ (j a b).app _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

theorem related_ratio (n : R.Comparisons) : m.Related n (m.ratio n) :=
  fun a b X => TensorIdentityAut.difference_app (R.T (a*b)).equiv (n.iso a b) (m.iso a b) X

variable {m} {n : R.Comparisons} {j : G → G → TensorIdentityAut C}

theorem Related.cmp_eq (h : m.Related n j) (a b t : G) (p : a*b = t) (X : C) :
    n.cmp a b t p X = m.cmp a b t p X ≫ (j a b).app ((R.F t).obj X) := by
  subst t
  rw [cmp_rfl, cmp_rfl, h a b X]

set_option maxHeartbeats 600000 in
/-- The two paths of length two acquire factors `j(a,b) j(ab,c)` and
`(a ⋅ j(b,c)) j(a,bc)`, respectively. The defect changes by a coboundary. -/
theorem Related.defect_change (h : m.Related n j) (a b c : G) :
    m.defect a b c * j (a*b) c * j a b =
      n.defect a b c * coefficients ρ a (j b c) * j a (b*c) := by
  apply TensorIdentityAut.ext_of_equivalence (R.T (a*(b*c))).equiv
  intro X
  have q := n.defect_eq a b c rfl rfl (mul_assoc a b c) rfl X
  simp only [h.cmp_eq, Functor.map_comp, Category.assoc] at q
  rw [← (j a b).naturality_assoc (m.cmp (a*b) c _ (mul_assoc a b c) X),
    m.defect_eq_assoc a b c rfl rfl (mul_assoc a b c) rfl, ← R.coefficients_app,
    ← (coefficients ρ a (j b c)).naturality_assoc (m.cmp a (b*c) _ rfl X)] at q
  have q' := (cancel_epi (m.cmp a (b*c) _ rfl X)).mp
    ((cancel_epi ((R.F a).map (m.cmp b c _ rfl X))).mp q)
  rw [mul_assoc, mul_comm (j (a*b) c) (j a b), mul_assoc (n.defect a b c), mul_comm (n.defect a b c)]
  simp only [TensorIdentityAut.mul_app, Category.assoc]
  exact q'

end BraidedAutEquivClass.Representatives.Comparisons
end CatLib
