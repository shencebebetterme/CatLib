/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:06:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EdgeSubstitution

/-! # Push a common four-point weight through a continuous substitution -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge Hodge.Weighted groupCohomology Boundary External
variable {n r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}


namespace Move
open Hodge.Weighted
variable (κ)

def functions (r : ℕ) : Submodule ℂ (GroupOf r 4 → ℂ) where
  carrier := {b | Continuous fun x => κ (b x)}
  zero_mem' := show Continuous (fun _ : GroupOf r 4 => κ 0) from continuous_const
  add_mem' := by
    intro b c u v
    change Continuous fun x => κ (b x) at u
    change Continuous fun x => κ (c x) at v
    simpa only [Set.mem_ofPred_eq,Pi.add_apply,map_add] using! u.add v
  smul_mem' := by
    intro z b u
    change Continuous fun x => κ (b x) at u
    simpa only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,map_mul] using!
      (continuous_const (y := κ z)).mul u

def reading (r : ℕ) : functions κ r →ₗ[ℂ] (Ordered r 4 → ℂ) where
  toFun b z := b.val (External.Companion.incl _ z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem faithful (r : ℕ) : LinearMap.ker (reading κ r) = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro b c e
  apply Subtype.ext
  funext x
  apply κ.injective
  refine (incl_dense _).induction_on x (isClosed_eq b.property c.property) ?_
  intro z
  exact congrArg κ (congrFun e z)

def continuation (r : ℕ) : (Ordered r 4 → ℂ) →ₗ[ℂ] functions κ r :=
  (LinearMap.exists_leftInverse_of_injective _ (faithful κ r)).choose

theorem continuation_on {b : GroupOf r 4 → ℂ} (h : Continuous fun x => κ (b x))
    (x : GroupOf r 4) :
    (continuation κ r (fun z => b (External.Companion.incl _ z))).val x = b x := by
  have t : (continuation κ r).comp (reading κ r) = LinearMap.id :=
    (LinearMap.exists_leftInverse_of_injective _ (faithful κ r)).choose_spec
  exact congrArg (fun u : functions κ r => u.val x) (DFunLike.congr_fun t ⟨b,h⟩)

variable (δ) (μ : Hodge.Weighted.Weights (Ordered r 4))

def push : Hodge.Weighted.Weights (Ordered r 4) where
  toFun b := μ (fun z => (continuation κ r b).val (δ (External.Companion.incl _ z)))
  map_add' b c := by
    rw [map_add]
    exact μ.map_add (fun z => (continuation κ r b).val (δ (External.Companion.incl _ z)))
      (fun z => (continuation κ r c).val (δ (External.Companion.incl _ z)))
  map_smul' z b := by
    rw [map_smul]
    exact μ.map_smul z (fun a => (continuation κ r b).val (δ (External.Companion.incl _ a)))

/-- The same pushed functional works on vector-valued functions of every rank. -/
theorem push_lift [FiniteDimensional ℂ V] {b : GroupOf r 4 → V} (h : PlaceContinuous κ.toRingHom b) :
    lift (push κ δ μ) (fun z => b (External.Companion.incl _ z)) =
      lift μ (fun z => b (δ (External.Companion.incl _ z))) := by
  apply Weighted.ext
  intro L
  change L (value _ _) = L (value _ _)
  rw [Weighted.pair,Weighted.pair]
  apply congrArg μ
  funext z
  exact continuation_on κ (b := fun x => L (b x)) (h L) _

end Move

end Association

end CatLib.Frobenius.Growth
