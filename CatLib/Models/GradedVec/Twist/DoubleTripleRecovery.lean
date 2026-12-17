/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:44:12 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSupport
public import CatLib.FusionCategory.MugerDoubleCentralizer

/-! # Recovering a twisted bicharacter from the two centralizing subcategories

Take the support of S and the support of its Müger centralizer. On the product
of these groups the scalar of each crossing is independent of the object: it
is the inverse of the one on any test object with the complementary flux.
The double centralizer theorem recovers S from these data.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter TwistedGradedVec
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}

namespace TwistedGradedVec
variable [Finite G] (S T : ObjectProperty (Center (TwistedGradedVec ω h)))
  [S.IsMonoidal] [T.IsMonoidal] (central : S ≤ braidedCentralizer T)
include central

/-- The supports of two mutually centralizing collections commute elementwise. -/
theorem fluxGroup_commute {a b : G} (ha : a ∈ fluxGroup S) (hb : b ∈ fluxGroup T) :
    a*b=b*a := by
  obtain ⟨X,hx,fa⟩ := ha
  obtain ⟨Y,hy,fb⟩ := hb
  exact commute_of_centralizes (central X hx Y hy) fa fb

/-- On any occurring pair (a,b) a single scalar t works simultaneously for
every X ∈ S and its inverse for every Y ∈ T. Elsewhere take t = 1. -/
theorem exists_common_scalar (a b : G) :
    ∃ t : kˣ, (¬(a ∈ fluxGroup S ∧ b ∈ fluxGroup T) → t = 1) ∧
      ∀ (ha : a ∈ fluxGroup S) (hb : b ∈ fluxGroup T),
        (∀ X, S X → HasFlux X a → ActsBy X (fluxGroup_commute S T central ha hb) t) ∧
        (∀ Y, T Y → HasFlux Y b → ActsBy Y (fluxGroup_commute S T central ha hb).symm t⁻¹) := by
  by_cases pair : a ∈ fluxGroup S ∧ b ∈ fluxGroup T
  · obtain ⟨X,hx,fa⟩ := pair.1
    obtain ⟨Y,hy,fb⟩ := pair.2
    obtain ⟨p,t,r,s⟩ := centralizes_iff_flux.mp (central X hx Y hy) a b fa fb
    refine ⟨t,fun hne => (hne pair).elim, fun _ _ => ⟨?_,?_⟩⟩
    · intro U hu fu
      obtain ⟨_,u,r',s'⟩ := centralizes_iff_flux.mp (central U hu Y hy) a b fu fb
      exact inv_injective (s'.unique s fb) ▸ r'
    · intro W hw fw
      obtain ⟨_,u,r',s'⟩ := centralizes_iff_flux.mp (central X hx W hw) a b fa fw
      exact r'.unique r fa ▸ s'
  · exact ⟨1,fun _ => rfl, fun ha hb => (pair ⟨ha,hb⟩).elim⟩

/-- Centralizing monoidal collections are contained in the subcategories of
a triple and its inverse transpose, with exactly their own support groups. -/
theorem exists_containing_triple :
    ∃ P : DoubleTriple ω, P.K = fluxGroup S ∧ P.H = fluxGroup T ∧
      S ≤ P.objects h ∧ T ≤ P.swap.objects h := by
  choose B spec using exists_common_scalar S T central
  let P : DoubleTriple ω := {
    K := fluxGroup S
    H := fluxGroup T
    B := B
    normalK := inferInstance
    normalH := inferInstance
    commute := fun ha hb => fluxGroup_commute S T central ha hb
    outside := fun {a b} => (spec a b).1
    rows := invariant_of_scalars S (fluxGroup T) inferInstance B
      (fun ha hb => fluxGroup_commute S T central ha hb) (by
        intro Z a b hz fa hb
        exact ((spec a b).2 ⟨Z,hz,fa⟩ hb).1 Z hz fa)
    columns := invariant_of_scalars T (fluxGroup S) inferInstance (fun b a => (B a b)⁻¹)
      (fun hb ha => (fluxGroup_commute S T central ha hb).symm) (by
        intro Z b a hz fb ha
        exact ((spec a b).2 ha ⟨Z,hz,fb⟩).2 Z hz fb) }
  refine ⟨P,rfl,rfl,?_,?_⟩
  · intro Z hz a fa
    have ha : a ∈ fluxGroup S := ⟨Z,hz,fa⟩
    exact ⟨ha,fun b hb => ((spec a b).2 ha hb).1 Z hz fa⟩
  · intro Z hz b fb
    have hb : b ∈ fluxGroup T := ⟨Z,hz,fb⟩
    exact ⟨hb,fun a ha => ((spec a b).2 ha hb).2 Z hz fb⟩

end TwistedGradedVec

namespace DoubleTriple
variable [Fintype G] (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  {P Q : DoubleTriple ω}

include n in
/-- Inclusion S(P) ⊆ S(Q) implies K_P ⊆ K_Q, by testing the regular object. -/
theorem K_le_of_objects_le (le : P.objects h ≤ Q.objects h) : P.K ≤ Q.K :=
  fun a ha => (le _ (P.regular_mem h n) a ((P.regular_support h n a).mpr ha)).choose

include n in
/-- The full collection of objects determines K, H and every scalar B(a,b). -/
theorem eq_of_objects_eq (e : P.objects h = Q.objects h) : P = Q := by
  have eqK : P.K = Q.K := le_antisymm (K_le_of_objects_le h n e.le)
    (K_le_of_objects_le h n e.ge)
  have swapEq : P.swap.objects h = Q.swap.objects h := by
    rw [← P.centralizer_objects h n, ← Q.centralizer_objects h n, e]
  have eqH : P.H = Q.H := le_antisymm (K_le_of_objects_le h n swapEq.le)
    (K_le_of_objects_le h n swapEq.ge)
  refine DoubleTriple.ext eqK eqH ?_
  funext a b
  by_cases pair : a ∈ P.K ∧ b ∈ P.H
  · have fa := (P.regular_support h n a).mpr pair.1
    obtain ⟨_,scalar⟩ := e.le _ (P.regular_mem h n) a fa
    exact (P.regular_actsBy h n pair.1 pair.2).unique (scalar b (eqH ▸ pair.2)) fa
  · rw [P.outside pair, Q.outside (by rwa [← eqK,← eqH])]

attribute [local instance] centerRigid fusionCategory_center braidedFusionCenter
variable [IsAlgClosed k] [CharZero k]
include n

/-- Every fusion subcategory of the twisted graded center is S(K,H,B).
The proof uses nondegeneracy of the center to identify S with S″. -/
theorem exists_subcategory (S : ClosedSimpleClasses k (Center (TwistedGradedVec ω h))) :
    ∃ P : DoubleTriple ω, P.subcategory h = S := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center (TwistedGradedVec ω h))
  let := Fintype.ofFinite (SimpleClass (Center (TwistedGradedVec ω h)))
  have central : S.property ≤ braidedCentralizer S.centralizer.property := by
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property]
    exact le_doubleCentralizer _
  obtain ⟨P,_,_,left,right⟩ := exists_containing_triple _ _ central
  refine ⟨P,le_antisymm ?_ ?_⟩
  · have dd := S.doubleCentralizer_of_ambient_nondegenerate (isMugerNondegenerate_center k)
    apply (ClosedSimpleClasses.property_le_iff _ _).mp
    rw [P.subcategory_property h n, ← dd, ClosedSimpleClasses.centralizer, centralizerClasses_property]
    exact fun X hx Y hy => P.centralizes_swap h hx (right Y hy)
  · apply (ClosedSimpleClasses.property_le_iff _ _).mp
    rw [P.subcategory_property h n]
    exact left

/-- Classification by commuting normal K,H and a G-invariant ω-bicharacter B.
The inverse is unique because both supports and all scalar actions are recovered. -/
def centerSubcategoryClassification (n : IsNormalizedAssociator ω) : DoubleTriple ω ≃
    ClosedSimpleClasses k (Center (TwistedGradedVec ω h)) :=
  Equiv.ofBijective (fun P => P.subcategory h) ⟨by
    intro P Q e
    apply eq_of_objects_eq h n
    rw [← P.subcategory_property h n, ← Q.subcategory_property h n]
    exact congrArg ClosedSimpleClasses.property e,
    exists_subcategory h n⟩

end DoubleTriple
end CatLib
