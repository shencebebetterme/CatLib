/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:40:52 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleRegularFamily
public import CatLib.FusionCategory.MugerLattice

/-! # The fusion subcategory of a twisted bicharacter

The subcategory S(K,H,B) consists of objects supported on K with each b ∈ H
acting on the a-fibre by B(a,b). It is exactly the centralizer of the regular
object for the inverse transpose triple, so closure under tensor products,
duals and summands follows from the general Müger centralizer construction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
namespace DoubleTriple
variable (P : DoubleTriple ω)

/-- The object condition defining S(K,H,B). For every nonzero X_a one has
a ∈ K and r_b|X_a = B(a,b) id for all b ∈ H. -/
def objects : ObjectProperty (Center (TwistedGradedVec ω h)) :=
  fun X => ∀ a, HasFlux X a → ∃ ha : a ∈ P.K,
    ∀ b (hb : b ∈ P.H), ActsBy X (P.commute ha hb) (P.B a b)

/-- Objects of a triple and its inverse transpose centralize one another. -/
theorem centralizes_swap {X Y : Center (TwistedGradedVec ω h)}
    (hx : P.objects h X) (hy : P.swap.objects h Y) : Centralizes X Y := by
  apply centralizes_iff_flux.mpr
  intro a b ha hb
  obtain ⟨ka,fa⟩ := hx a ha
  obtain ⟨kb,fb⟩ := hy b hb
  exact ⟨P.commute ka kb, P.B a b, fa b kb, fb a ka⟩

variable [Fintype G]

theorem regular_mem : P.objects h (P.regularObject h n) := by
  intro a ha
  have ka := (P.regular_support h n a).mp ha
  exact ⟨ka,fun _ hb => P.regular_actsBy h n ka hb⟩

/-- Testing the single object F(H,K,(Bᵀ)⁻¹) detects membership in S(K,H,B). -/
theorem mem_iff_centralizes_regular (X : Center (TwistedGradedVec ω h)) :
    P.objects h X ↔ Centralizes X (P.swap.regularObject h n) := by
  refine ⟨fun hx => P.centralizes_swap h hx (P.swap.regular_mem h n), fun e a ha => ?_⟩
  have test := centralizes_iff_flux.mp e a
  obtain ⟨_,_,_,act⟩ := test 1 ha ((P.swap.regular_support h n 1).mpr P.H.one_mem)
  have ka : a ∈ P.K := P.swap.mem_of_regular_scalar h n act
  refine ⟨ka,fun b hb => ?_⟩
  have nt := (P.swap.regular_support h n b).mpr hb
  obtain ⟨p,t,f,g⟩ := test b ha nt
  have inv : t⁻¹ = (P.B a b)⁻¹ := g.unique (P.swap.regular_actsBy h n hb ka) nt
  exact inv_injective inv ▸ f

include n in
/-- For arbitrary fields, centralization exchanges the two support subgroups
and inverts and transposes the scalar function. -/
theorem centralizer_objects : braidedCentralizer (P.objects h) = P.swap.objects h := by
  funext X
  apply propext
  constructor
  · intro hx
    apply (P.swap.mem_iff_centralizes_regular h n X).mpr
    rw [P.swap_swap]
    exact hx _ (P.regular_mem h n)
  · exact fun hx Y hy => (P.centralizes_swap h hy hx).symm

end DoubleTriple

attribute [local instance] centerRigid fusionCategory_center
variable [Fintype G] [IsAlgClosed k] [CharZero k]

/-- The braided fusion structure on Z(Vec_G^ω) uses the canonical center duals. -/
@[instance_reducible] def TwistedGradedVec.braidedFusionCenter :
    BraidedFusionCategory k (Center (TwistedGradedVec ω h)) := by
  let := FusionCategory.center k (TwistedGradedVec ω h)
  exact BraidedFusionCategory.ofExisting k _

attribute [local instance] braidedFusionCenter

namespace DoubleTriple
variable (P : DoubleTriple ω)

/-- The closed simple classes of the fusion subcategory S(K,H,B) ⊆ Z(Vec_G^ω). -/
def subcategory : ClosedSimpleClasses k (Center (TwistedGradedVec ω h)) :=
  centralizerClasses k (P.swap.objects h)

include n in
/-- The full subcategory defined by the simple classes has exactly the specified
support and scalar restrictions, including on reducible objects. -/
theorem subcategory_property : (P.subcategory h).property = P.objects h := by
  rw [subcategory, centralizerClasses_property, P.swap.centralizer_objects h n, P.swap_swap]

include n in
/-- The Müger centralizer of S(K,H,B) is S(H,K,(Bᵀ)⁻¹). -/
theorem centralizer_subcategory : (P.subcategory h).centralizer = P.swap.subcategory h := by
  rw [ClosedSimpleClasses.centralizer, P.subcategory_property h n, subcategory, P.swap_swap]

end DoubleTriple
end CatLib
