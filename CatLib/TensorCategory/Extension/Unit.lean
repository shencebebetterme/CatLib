/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:45:26 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Defect

/-! # The missing unit of an associative multiplication system

Since `T 1` is an equivalence, an associative system `μ` determines its
unit isomorphism. In particular, vanishing of the third obstruction needs
no extra normalization hypothesis on the comparison maps.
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

/-- The class of `T 1` is the class of the identity functor. -/
theorem unit_exists (R : Representatives ρ) :
    ∃ i : R.F 1 ≅ 𝟭 C, i.hom.IsMonoidal :=
  (of_eq_iff (F := R.T 1) (G := LinearBraidedEquivalence.refl)).mp
    ((R.represents 1).trans (map_one ρ))

/-- Correct any isomorphism `T 1 ≅ 𝟭 C` using `μ(1,1)`. The resulting
unit comparison satisfies `T 1 (ε_X) = μ(1,1)_X`. -/
def unitIso : R.F 1 ≅ 𝟭 C :=
  let i := (unit_exists R).choose
  (R.F 1).rightUnitor.symm ≪≫ Functor.isoWhiskerLeft (R.F 1) i.symm ≪≫
    m.atProduct 1 1 1 (one_mul 1) ≪≫ i

instance : m.unitIso.hom.IsMonoidal := by
  let i := (unit_exists R).choose
  let : i.hom.IsMonoidal := (unit_exists R).choose_spec
  exact inferInstanceAs (((R.F 1).rightUnitor.inv ≫ Functor.whiskerLeft (R.F 1) i.inv ≫
    (m.atProduct 1 1 1 (one_mul 1)).hom ≫ i.hom).IsMonoidal)

theorem map_unitIso (X : C) :
    (R.F 1).map (m.unitIso.hom.app X) = m.cmp 1 1 1 (one_mul 1) X := by
  let i := (unit_exists R).choose
  apply (cancel_mono (i.hom.app X)).mp
  have h := i.hom.naturality (m.unitIso.hom.app X)
  change _ ≫ i.hom.app X = i.hom.app ((R.F 1).obj X) ≫ m.unitIso.hom.app X at h
  refine h.trans ?_
  change i.hom.app ((R.F 1).obj X) ≫ 𝟙 _ ≫ i.inv.app ((R.F 1).obj X) ≫ _ ≫ i.hom.app X = _
  rw [Category.id_comp, Iso.hom_inv_id_app_assoc]

variable {m}

/-- Component form of associativity, including an arbitrary reindexing. -/
@[reassoc] theorem Associative.cmp (h : m.Associative) (a b c : G) {ab bc t : G}
    (p : a*b = ab) (q : b*c = bc) (l : ab*c = t) (r : a*bc = t) (X : C) :
    m.cmp a b ab p ((R.F c).obj X) ≫ m.cmp ab c t l X =
      (R.F a).map (m.cmp b c bc q X) ≫ m.cmp a bc t r X := by
  rw [m.defect_eq a b c p q l r, m.associative_iff.mp h, TensorIdentityAut.one_app, Category.comp_id]

/-- The left unit constraint `μ(1,g)_X = ε_(T g X)` follows by cancelling
the comparison in the associativity square for `(1,1,g)`. -/
theorem Associative.unit_left (h : m.Associative) (g : G) (X : C) :
    m.cmp 1 g g (one_mul g) X = m.unitIso.hom.app ((R.F g).obj X) := by
  apply (R.F 1).map_injective
  rw [m.map_unitIso]
  apply (cancel_mono (m.cmp 1 g g (one_mul g) X)).mp
  exact (h.cmp 1 1 g (one_mul 1) (one_mul g) (one_mul g) (one_mul g) X).symm

/-- The right unit constraint `μ(g,1)_X = T g (ε_X)`. -/
theorem Associative.unit_right (h : m.Associative) (g : G) (X : C) :
    m.cmp g 1 g (mul_one g) X = (R.F g).map (m.unitIso.hom.app X) := by
  have eq := (cancel_mono (m.cmp g 1 g (mul_one g) X)).mp
    (h.cmp g 1 1 (mul_one g) (one_mul 1) (mul_one g) (mul_one g) X)
  apply (cancel_epi (m.cmp g 1 g (mul_one g) ((R.F 1).obj X))).mp
  have q := m.cmp_naturality g 1 g (mul_one g) (m.unitIso.hom.app X)
  rw [m.map_unitIso, ← eq] at q
  exact q

end BraidedAutEquivClass.Representatives.Comparisons
end CatLib
