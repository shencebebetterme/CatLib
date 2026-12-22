/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:47:04 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.TwoFactors
public import CatLib.FusionCategory.Pointed.Bitransitive.RestrictedTransport
public import CatLib.FusionCategory.Pointed.Bitransitive.Representation

/-! # The left stabilizer gives the preimage under left-to-right transport -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.TwoFactors
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter GradedVec SubgroupDatum
open MonoidalLeftAction BraidedAutEquivClass
open scoped Classical MonoidalLeftAction
attribute [local instance] FusionCategory.reverseTensor monoidalOppositeLeftAction
  Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
variable {k G : Type} [Field k] [Group G] [Fintype G] [IsAlgClosed k] [CharZero k]
local instance : Finite Gᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
variable (P : SubgroupDatum (trivialTwist k (G × Gᵐᵒᵖ)))
  (h : Bitransitive.Admissible P.H P.ψ (left G).range (right G).range)
local notation "V" => Untwisted k G
local notation "T" => Untwisted k (G × Gᵐᵒᵖ)
local notation "A" => standard k G
local notation "ModP" => RightModules P.alg.X
local notation "m" => RightModules.regular P.alg.X
local notation "h₀" => trivialTwist k G
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)
local notation "Triples" => DoubleTriple (fun _ _ _ : G => (1 : kˣ))
local instance : LinearModuleCategory (Untwisted k (G × Gᵐᵒᵖ)) (RightModules P.alg.X) k :=
  RightModules.linearModuleCategory k P.alg.X
local instance : Simple (RightModules.regular P.alg.X) := P.regular_simple
local instance : FiniteAbelianCategory k (RightModules P.alg.X) :=
  RightModules.finiteAbelian k P.alg

include h in
theorem equivalence :
    letI := (A).leftAction (ModP)
    letI := (A).rightAction (ModP)
    letI := (A).leftLinear (ModP)
    letI := (A).rightLinear (ModP)
    (((A).bimodule (ModP)).dualTranslations k).IsEquivalence := by
  let := (A).leftAction (ModP)
  let := (A).rightAction (ModP)
  let := (A).bimodule (ModP)
  let := (A).leftLinear (ModP)
  let := (A).rightLinear (ModP)
  obtain ⟨N,c,a,l,u,v,d,fn,ln,rn,⟨q⟩⟩ := (invertible_iff P (A)).mpr h
  exact q.dual_equivalence

/-- The actual Morita representative of M(L,μ). -/
def model (h : Bitransitive.Admissible P.H P.ψ (left G).range (right G).range) :
    MoritaModule k (V) (V) := by
  let := (A).leftAction (ModP)
  let := (A).rightAction (ModP)
  let := (A).bimodule (ModP)
  let := (A).leftLinear (ModP)
  let := (A).rightLinear (ModP)
  exact ((A).bimodule (ModP)).toMorita k (equivalence P h)

/-- In convention (12) the first-axis restriction describes Φ⁻¹(Rep G).
The comparison is in alternating bicharacter coordinates. -/
theorem preimage :
    ∃ Q : Triples, Q.Alternating ∧
      (show BraidedAutEquivClass k (Center (V)) from of (model P h).transport) • (show ClosedSimpleClasses k (Center (V)) from Q.subcategory (h₀)) = S₀ ∧
      (∀ a, a ∈ Q.K ↔ left G a ∈ P.H) ∧
      ∀ a (ha : left G a ∈ P.H) b (hb : left G b ∈ P.H),
        Q.B a b = P.ψ ⟨left G a,ha⟩ ⟨left G b,hb⟩ / P.ψ ⟨left G b,hb⟩ ⟨left G a,ha⟩ := by
  let n := trivial_normalized (𝕜 := k) G
  let E : LinearBraidedEquivalence k (Center (V)) (Center (V)) := (model P h).transport
  have w := ((canonicalCopy (𝕜 := k) G).property.smul (of E)⁻¹).lagrangian
  obtain ⟨⟨Q,hq⟩,e⟩ := (DoubleTriple.lagrangianClassification (h₀) n).surjective ⟨_,w⟩
  have eq : of E • (show ClosedSimpleClasses k (Center (V)) from Q.subcategory (h₀)) = S₀ := by
    exact (inv_smul_eq_iff.mp (congrArg Subtype.val e).symm).symm
  refine ⟨Q,hq,eq,?_⟩
  let Z := Q.regularObject (h₀) n
  have hz : (S₀).property (E.equiv.functor.obj Z) := by
    apply ((smul_eq_iff E _ _).mp eq Z).mp
    rw [Q.subcategory_property (h₀) n]
    exact Q.regular_mem (h₀) n
  let := (A).leftAction (ModP)
  let := (A).leftLinear (ModP)
  have s : SeparatingReturns Z (m) := (model P h).separating Z (m) (canonical_sum _ hz)
  have kh : Q.K = Q.H := congrArg DoubleTriple.H hq.1
  have labels (a : G) : a ∈ Q.K ↔ left G a ∈ P.H := by
    constructor
    · intro ha
      have t := flux_returns s ((Q.regular_support (h₀) n a).mpr ha)
      exact (P.return_iff ((A).leftLine a)).mp t
    · intro ha
      rw [kh]
      exact Q.mem_of_regular_scalar (h₀) n (P.restricted_transport commute Z
        (show left G 1 ∈ P.H by rw [map_one]; exact P.H.one_mem) ha (by simp) s)
  refine ⟨labels,fun a ha b hb => ?_⟩
  have ax := (labels a).mpr ha
  have bx : b ∈ Q.H := kh ▸ (labels b).mpr hb
  exact (Q.regular_actsBy (h₀) n ax bx).unique
    (P.restricted_transport commute Z ha hb (Q.commute ax bx) s)
    ((Q.regular_support (h₀) n a).mpr ax)

end CatLib.TwistedGradedVec.TwoFactors
