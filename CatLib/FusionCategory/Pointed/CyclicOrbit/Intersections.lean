/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:56:51 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Parameters
public import CatLib.Models.GradedVec.Twist.TripleDimension
public import CatLib.FusionCategory.Center.GrassmannianAction
public import CatLib.FusionCategory.Center.TransverseEquivalence

/-! # Intersections of Lagrangian subcategories with trivial bicharacters -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open TwistedGradedVec.SubgroupDatum
open scoped Classical IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
local notation "h₀" => trivialTwist k G
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "V" => Untwisted k G
local notation "Sub" => ClosedSimpleClasses k (Center (Untwisted k G))

namespace DoubleTriple
variable (U W : Subgroup G) [U.Normal] [W.Normal] [IsMulCommutative U] [IsMulCommutative W]

variable (k) in
/-- The subgroup controlling flux intersects, and the subgroup acting
trivially joins. The two normal abelian subgroups need not commute. -/
theorem diagonal_intersection :
    ∃ P : DoubleTriple w, P.K = U ⊓ W ∧ P.H = U ⊔ W ∧
      (diagonal kˣ U).subcategory (h₀) ⊓ (diagonal kˣ W).subcategory (h₀) =
        P.subcategory (h₀) := by
  let n := trivial_normalized (𝕜 := k) G
  let c : ∀ {a b}, a ∈ U ⊓ W → b ∈ U ⊔ W → a*b=b*a := by
    intro a b ha hb
    obtain ⟨x,hx,y,hy,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hb
    rw [← mul_assoc,(diagonal kˣ U).commute ha.1 hx,mul_assoc,
      (diagonal kˣ W).commute ha.2 hy,mul_assoc]
  let P := plain kˣ (U ⊓ W) (U ⊔ W) c
  refine ⟨P,rfl,rfl,?_⟩
  apply BraidedAutEquivClass.eq_of_properties
  intro X
  rw [ClosedSimpleClasses.property_inf,subcategory_property _ n,subcategory_property _ n,
    subcategory_property _ n]
  constructor
  · rintro ⟨u,v⟩ a fa
    obtain ⟨hu,t⟩ := u a fa
    obtain ⟨hv,s⟩ := v a fa
    refine ⟨⟨hu,hv⟩,fun b hb => ?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
      (show b ∈ U ⊔ W from hb)
    intro z
    let p := (diagonal kˣ U).commute hu hx
    let q := (diagonal kˣ W).commute hv hy
    let r := c ⟨hu,hv⟩ hb
    have eq := centralTransport_comp X x y p q z r
    have tx : centralTransport X x p z = (1 : k) • z := t x hx z
    have sy : centralTransport X y q z = (1 : k) • z := s y hy z
    rw [tx,one_smul,sy,one_smul] at eq
    change centralTransport X (x*y) r z = (1 : k) • z
    simpa [doubleTheta] using eq.symm
  · intro h
    constructor
    · intro a fa
      obtain ⟨ha,t⟩ := h a fa
      exact ⟨ha.1,fun b hb => t b (show b ∈ U ⊔ W from (le_sup_left : U ≤ U ⊔ W) hb)⟩
    · intro a fa
      obtain ⟨ha,t⟩ := h a fa
      exact ⟨ha.2,fun b hb => t b (show b ∈ U ⊔ W from (le_sup_right : W ≤ U ⊔ W) hb)⟩

theorem diagonal_intersection_dim [Fintype (SimpleClass (Center (Untwisted k G)))] :
    ((diagonal kˣ U).subcategory (h₀) ⊓ (diagonal kˣ W).subcategory (h₀)).fpDim =
      (Nat.card ↥(U ⊓ W : Subgroup G) : ℝ) * (U ⊔ W).index := by
  obtain ⟨P,e,f,q⟩ := diagonal_intersection k U W
  rw [q,subcategory_fpDim _ (trivial_normalized G),e,f]

end DoubleTriple

namespace BraidedAutEquivClass
omit [CharZero k]
variable {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (a : BraidedAutEquivClass k C) (S T : ClosedSimpleClasses k C)

theorem fpDim_smul : (a • S).fpDim = S.fpDim := by
  refine Quotient.inductionOn a fun E => ?_
  let F := E.equiv
  let := E.additive
  let := E.linear
  have eq : ClosedSimpleClasses.comapEquivalence k F (of E • S) = S :=
    (pullback (of E)).apply_symm_apply S
  exact (ClosedSimpleClasses.fpDim_comapEquivalence k E.equiv (of E • S)).symm.trans
    (congrArg ClosedSimpleClasses.fpDim eq)

theorem fpDim_smul_inf : (a • S ⊓ a • T).fpDim = (S ⊓ T).fpDim := by
  have e : a • S ⊓ a • T = a • (S ⊓ T) := ((pullback a).symm.map_inf S T).symm
  rw [e,fpDim_smul]

end BraidedAutEquivClass
end CatLib
