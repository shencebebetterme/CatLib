/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:33:40 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSubcategoryClassification
public import CatLib.FusionCategory.CentralizerTransport

/-! # Order and centralization of twisted-double subcategories

Write `S(P)` for the subcategory with parameters `P = (K,H,B)`. The regular
objects of `P` and its inverse transpose detect the two support inclusions.
See Naidu, Nikshych and Witherspoon, *Fusion subcategories of representation
categories of twisted quantum doubles of finite groups*, Lemma 5.10 and
Propositions 6.1 and 6.5(i).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter TwistedGradedVec
attribute [local instance] centerRigid fusionCategory_center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
universe u
variable {G k : Type u} [Group G] [Fintype G] [Field k]
  {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

include n in
/-- On arbitrary objects in the graded center, containment `S(P) ≤ S(Q)`
means inclusion on flux groups, reverse inclusion on scalar subgroups and
agreement of the scalar actions on `P.K × Q.H`. -/
theorem DoubleTriple.objects_le_iff (P Q : DoubleTriple ω) :
    P.objects h ≤ Q.objects h ↔ P.K ≤ Q.K ∧ Q.H ≤ P.H ∧
      ∀ a ∈ P.K, ∀ b ∈ Q.H, P.B a b = Q.B a b := by
  constructor
  · intro le
    have rev : Q.swap.objects h ≤ P.swap.objects h := by
      rw [← Q.centralizer_objects h n, ← P.centralizer_objects h n]
      exact braidedCentralizer_antitone le
    have sub : Q.H ≤ P.H := DoubleTriple.K_le_of_objects_le h n rev
    refine ⟨DoubleTriple.K_le_of_objects_le h n le, sub, ?_⟩
    intro a ha b hb
    have fa := (P.regular_support h n a).mpr ha
    obtain ⟨_,scalar⟩ := le _ (P.regular_mem h n) a fa
    exact (P.regular_actsBy h n ha (sub hb)).unique (scalar b hb) fa
  · rintro ⟨flux,sub,agree⟩ X hx a fa
    obtain ⟨ha,scalar⟩ := hx a fa
    refine ⟨flux ha, ?_⟩
    intro b hb
    rw [← agree a ha b hb]
    exact scalar b (sub hb)

namespace TwistedDouble
variable [IsAlgClosed k] [CharZero k]

/-- The representation category of the twisted double with its transported
braiding `vₐ ⊗ wᵦ ↦ wᵦ ⊗ vₐ Uᵦ`. -/
@[instance_reducible] def repBraidedFusion : BraidedFusionCategory k (Rep h n) :=
  BraidedFusionCategory.ofExisting k _

attribute [local instance] repBraidedFusion
local notation "S" => subcategoryClassification h n

/-- The centralizer of the actual right-module subcategory `S(K,H,B)` is
`S(H,K,(Bᵀ)⁻¹)`. -/
theorem subcategoryClassification_centralizer (P : DoubleTriple ω) :
    (S P).centralizer = S P.swap := by
  let e := (braidedCenterEquivalence h n).symm
  let : e.functor.Additive := centerInverseAdditive h n
  let : e.functor.Linear k := centerInverseLinear h n
  let : e.functor.Braided := inferInstanceAs (braidedCenterEquivalence h n).inverse.Braided
  exact (ClosedSimpleClasses.centralizer_comapEquivalence k e (P.subcategory h)).trans
    (congrArg (ClosedSimpleClasses.comapEquivalence k e) (P.centralizer_subcategory h n))

/-- The inclusion `S(P) ≤ S(Q)` is equivalent to `P.K ≤ Q.K`, `Q.H ≤ P.H`
and equality of the bicharacters on `P.K × Q.H`. -/
theorem subcategoryClassification_le_iff (P Q : DoubleTriple ω) :
    S P ≤ S Q ↔ P.K ≤ Q.K ∧ Q.H ≤ P.H ∧
      ∀ a ∈ P.K, ∀ b ∈ Q.H, P.B a b = Q.B a b := by
  let e := (braidedCenterEquivalence h n).symm
  let : e.functor.Additive := centerInverseAdditive h n
  let : e.functor.Linear k := centerInverseLinear h n
  let pull := ClosedSimpleClasses.comapEquivalence k e
  change pull (P.subcategory h) ≤ pull (Q.subcategory h) ↔ _
  rw [pull.le_iff_le, ← ClosedSimpleClasses.property_le_iff, P.subcategory_property h n,
    Q.subcategory_property h n, DoubleTriple.objects_le_iff h n]

/-- Symmetry of `S(K,H,B)`, expressed as `S ≤ S′`, holds exactly when
`K ≤ H` and `B(a,b) * B(b,a) = 1` for all `a,b ∈ K`. -/
theorem subcategoryClassification_symmetric_iff (P : DoubleTriple ω) :
    S P ≤ (S P).centralizer ↔ P.K ≤ P.H ∧
      ∀ a ∈ P.K, ∀ b ∈ P.K, P.B a b * P.B b a = 1 := by
  rw [subcategoryClassification_centralizer, subcategoryClassification_le_iff]
  change P.K ≤ P.H ∧ P.K ≤ P.H ∧
    (∀ a ∈ P.K, ∀ b ∈ P.K, P.B a b = (P.B b a)⁻¹) ↔ _
  simp only [eq_inv_iff_mul_eq_one, and_self_left]

end TwistedDouble
end CatLib
