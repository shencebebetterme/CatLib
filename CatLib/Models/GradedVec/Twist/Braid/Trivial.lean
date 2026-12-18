/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:00:48 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Finiteness
public import CatLib.Models.GradedVec.Twist.DoubleSubcategory

/-! # The endpoint obstruction at the trivial grading group -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open CategoryTheory MonoidalCategory BraidedCategory GradedVec TwistedGradedVec ArtinBraid
open Limits
set_option backward.isDefEq.respectTransparency false

section
variable (D : Type*) [Category* D] [MonoidalCategory D] [BraidedCategory D]
  [Preadditive D] [MonoidalPreadditive D] [HasBinaryBiproducts D] [Simple (𝟙_ D)]

/-- Swapping the two distinct biproduct summands is detected by their projections. -/
theorem swap_ne_id : (β_ (𝟙_ D ⊞ 𝟙_ D) (𝟙_ D ⊞ 𝟙_ D)).hom ≠ 𝟙 _ := by
  intro e
  let i : 𝟙_ D ⟶ 𝟙_ D ⊞ 𝟙_ D := biprod.inl
  let j : 𝟙_ D ⟶ 𝟙_ D ⊞ 𝟙_ D := biprod.inr
  have t := braiding_naturality i j
  rw [e,Category.comp_id] at t
  have q := congrArg (fun f => f ≫ ((biprod.fst : 𝟙_ D ⊞ 𝟙_ D ⟶ 𝟙_ D) ⊗ₘ
    (biprod.snd : 𝟙_ D ⊞ 𝟙_ D ⟶ 𝟙_ D))) t
  simp [tensorHom_comp_tensorHom,i,j] at q
  apply id_nonzero (𝟙_ D)
  apply (whiskerLeft_iff _ _).mp
  simpa using q

theorem two_strands :
    Nontrivial (rep (𝟙_ D ⊞ 𝟙_ D) 2).range := by
  let X := 𝟙_ D ⊞ 𝟙_ D
  let i : Fin (2-1) := ⟨0,by decide⟩
  refine ⟨⟨(rep X 2).rangeRestrict (generator 2 i),1,?_⟩⟩
  intro e
  have r : action X (𝟙_ D) 2 (generator 2 i) = 1 := congrArg Subtype.val e
  rw [action_generator] at r
  have a : (lastCrossing X (𝟙_ D)).hom = 𝟙 _ := congrArg (fun a => a.asIso.hom) r
  apply swap_ne_id D
  apply (whiskerLeft_iff _ _).mp
  have b := congrArg (fun f => (α_ (𝟙_ D) X X).inv ≫ f ≫ (α_ (𝟙_ D) X X).hom) a
  simpa [lastCrossing] using b
end

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] [Subsingleton G]

theorem singleton_monomial (k G : Type u) [Field k] [Group G] [Fintype G] [Subsingleton G]
    (n : ℕ) : Subsingleton (FullMonomial k G n) := by
  have : Subsingleton (Root k G) := by
    rw [Root,Fintype.card_eq_one_iff.mpr ⟨1,fun _ => Subsingleton.elim _ _⟩,rootsOfUnity_one]
    infer_instance
  infer_instance

attribute [local instance] FusionCenter.centerRigid TwistedGradedVec.braidedFusionCenter Abelian.hasFiniteBiproducts
/-- The finiteness conclusion still holds, but the stated subquotient
bound of Theorem 4.2 cannot hold without a nontriviality hypothesis. -/
theorem trivial_counterexample [IsAlgClosed k] [CharZero k]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) :
    ∃ X : Center (TwistedGradedVec ω h), Finite (rep X 2).range ∧
      ¬ ∃ S : Subgroup (FullMonomial k G 2),
        ∃ π : S →* (rep X 2).range, Function.Surjective π := by
  let D := Center (TwistedGradedVec ω h)
  refine ⟨𝟙_ D ⊞ 𝟙_ D,propertyF h _ 2,?_⟩
  rintro ⟨S,π,hπ⟩
  have := singleton_monomial k G 2
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have := two_strands D
  exact not_subsingleton _ (hπ.subsingleton)

end CatLib.TwistedBraid
