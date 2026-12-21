/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:40:49 +08:00
-/
module

public import CatLib.FusionCategory.Center.GrassmannianOrder
public import CatLib.Models.GradedVec.Twist.InducedTransport

/-! # The stabilizer action on alternating parameters -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
  TwistedGradedVec.braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G]
namespace TwistedGradedVec
open BraidedAutEquivClass
open SubgroupDatum
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
local notation "A" => BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G))
local notation "Sub" => ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))
open GradedVec
local notation "h₀" => trivialTwist 𝕜 G
local notation "Triples" => DoubleTriple (fun _ _ _ : G => (1 : 𝕜ˣ))
variable (p : MulAut G) (j : scalarCocycles G 𝕜ˣ)

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
theorem trivial_normalized (G : Type) [Group G] :
    IsNormalizedAssociator (fun _ _ _ : G => (1 : 𝕜ˣ)) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

/-- Proposition 7.11 in alternating bicharacter coordinates. The pullback p
moves the support by p⁻¹. The tensorator is indexed by target degrees. -/
theorem induction_action (P : Triples) (hp : P.Alternating) :
    ∃ Q : Triples, Q.Alternating ∧
      inductionClass p j • P.subcategory (h₀) = Q.subcategory (h₀) ∧
      (∀ a, a ∈ Q.K ↔ p a ∈ P.K) ∧
      ∀ a ∈ Q.K, ∀ b ∈ Q.K, Q.B a b = j.val a b / j.val b a * P.B (p a) (p b) := by
  let n := trivial_normalized (𝕜 := 𝕜) G
  have w := (P.lagrangian_iff (h₀) n).mpr hp
  have s := w.smul_over (centerRibbon_perron (h₀)) (inductionClass p j)
  obtain ⟨⟨Q,hq⟩,e⟩ := (DoubleTriple.lagrangianClassification (h₀) n).surjective ⟨_,s⟩
  have eq : inductionClass p j • P.subcategory (h₀) = Q.subcategory (h₀) :=
    (congrArg Subtype.val e).symm
  refine ⟨Q,hq,eq,?_⟩
  let E := linearMapEquivalence (k := 𝕜) (scalarAuto p j)
  have im (X : Z) : P.objects (h₀) X ↔ Q.objects (h₀) (E.equiv.functor.obj X) := by
    rw [← P.subcategory_property (h₀) n,← Q.subcategory_property (h₀) n]
    exact (smul_eq_iff E _ _).mp eq X
  let T := P.regularObject (h₀) n
  have y := (im T).mp (P.regular_mem (h₀) n)
  have k (a : G) : a ∈ Q.K ↔ p a ∈ P.K := by
    constructor
    · intro ha
      let W := Q.regularObject (h₀) n
      let X := E.equiv.inverse.obj W
      let i : E.equiv.functor.obj X ≅ W := E.equiv.counitIso.app W
      have t : (Q.subcategory (h₀)).property W := by
        rw [Q.subcategory_property (h₀) n]
        exact Q.regular_mem (h₀) n
      have b := (Q.subcategory (h₀)).property.prop_of_iso i.symm t
      rw [Q.subcategory_property (h₀) n] at b
      have nz : HasFlux W a := (Q.regular_support (h₀) n a).mpr ha
      let : Nontrivial ((eval 𝕜 a).obj ((Center.forget V).obj W)) := nz
      let r := (eval 𝕜 a).mapIso ((Center.forget V).mapIso i.symm)
      have nz' : HasFlux X (p a) := r.toLinearEquiv.injective.nontrivial
      exact ((im X).mpr b _ nz').choose
    · intro ha
      exact (y a ((P.regular_support (h₀) n _).mpr ha)).choose
  refine ⟨k, fun a ha b hb => ?_⟩
  have hk : P.K = P.H := congrArg DoubleTriple.H hp.1
  have hqk : Q.K = Q.H := congrArg DoubleTriple.H hq.1
  have u := (P.regular_support (h₀) n _).mpr ((k a).mp ha)
  obtain ⟨_,f⟩ := P.regular_mem (h₀) n (p a) u
  obtain ⟨_,g⟩ := y a u
  have c := Q.commute ha (hqk ▸ hb)
  exact (g b (hqk ▸ hb)).unique (ActsBy.induce p j c (f (p b) (hk ▸ (k b).mp hb))) u

end TwistedGradedVec
end CatLib
