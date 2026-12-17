/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:41:10 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Defect
public import CatLib.GroupTheory.TwistedCohomology

/-! # The categorical obstruction is a twisted three-cocycle

Compare the reductions of `T a ∘ T b ∘ T c ∘ T d` around the two sides of
the pentagon. A defect moved past `T a` is conjugated by `a`, accounting
for the coefficient action in the bar differential.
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

set_option maxHeartbeats 800000 in
/-- The comparison defect satisfies `δω = 1`, without any coherence hypothesis
on the pairwise comparison maps. -/
theorem defect_cocycle : IsTwistedThreeCocycle (coefficients ρ) m.defect := by
  intro a b c d
  let t := a*(b*(c*d))
  have p : (a*b)*c = a*(b*c) := mul_assoc a b c
  have q : (b*c)*d = b*(c*d) := mul_assoc b c d
  have r : (a*(b*c))*d = t := by simp [t, mul_assoc]
  have s : (a*b)*(c*d) = t := mul_assoc a b (c*d)
  apply TensorIdentityAut.ext_of_equivalence (R.T t).equiv
  intro X
  let A := m.cmp a b (a*b) rfl ((R.F c).obj ((R.F d).obj X)) ≫
    m.cmp (a*b) c (a*(b*c)) p ((R.F d).obj X) ≫ m.cmp (a*(b*c)) d t r X
  let P := (R.F a).map ((R.F b).map (m.cmp c d (c*d) rfl X)) ≫
    (R.F a).map (m.cmp b (c*d) (b*(c*d)) rfl X) ≫ m.cmp a (b*(c*d)) t rfl X
  have short : A = P ≫ (m.defect a b (c*d)).app ((R.F t).obj X) ≫
      (m.defect (a*b) c d).app ((R.F t).obj X) := by
    dsimp only [A, P]
    rw [m.defect_eq (a*b) c d p rfl r s,
      ← m.cmp_naturality_assoc a b (a*b) rfl,
      m.defect_eq_assoc a b (c*d) rfl rfl s rfl]
    simp only [Category.assoc]
  have long : A = P ≫ (coefficients ρ a (m.defect b c d)).app ((R.F t).obj X) ≫
      (m.defect a (b*c) d).app ((R.F t).obj X) ≫ (m.defect a b c).app ((R.F t).obj X) := by
    dsimp only [A, P]
    rw [m.defect_eq_assoc a b c rfl rfl p rfl,
      ← (m.defect a b c).naturality (m.cmp (a*(b*c)) d t r X),
      m.defect_eq_assoc a (b*c) d rfl q r rfl,
      ← Category.assoc, ← Functor.map_comp, m.defect_eq b c d rfl rfl q rfl,
      Functor.map_comp, Functor.map_comp, ← R.coefficients_app]
    simp only [Category.assoc]
    rw [← (coefficients ρ a (m.defect b c d)).naturality_assoc (m.cmp a (b*(c*d)) t rfl X)]
  have eq := (cancel_epi P).mp (short.symm.trans long)
  exact eq

end BraidedAutEquivClass.Representatives.Comparisons
end CatLib
