/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:43:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReversePeriods
public import CatLib.FusionCategory.Frobenius.FixedLift

/-! # A simultaneous linear average on four-point matrix coefficients

A finite linear relation between matrix coefficients can be tested in
one direct sum. Semisimplicity lifts any constant coefficient to a fixed
vector there. This allows us to choose a single linear functional for
all semisimple systems on the same fiber, including all intertwiners.
No finiteness or amenability of the group is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "G" => Ordered r 4

private theorem constant_coefficient {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G W} (ss : ρ.IsSemisimpleRepresentation)
    (L : Module.Dual ℂ W) (kill : ∀ y, (∀ g, ρ g y = y) → L y = 0)
    (v : W) (h : ∀ g, L (ρ g v) = 1) : False := by
  let K : Subrepresentation ρ := {
    toSubmodule := {
      carrier := {x | ∀ g, L (ρ g x) = 0}
      zero_mem' := fun g => by rw [map_zero,map_zero]
      add_mem' := fun {x y} a b g => by rw [map_add,map_add,a g,b g,add_zero]
      smul_mem' := fun c x a g => by rw [map_smul,map_smul,a g,smul_zero] }
    apply_mem_toSubmodule := fun g {_} a k => by
      rw [← Module.End.mul_apply,← map_mul]; exact a _ }
  have hv (g) : ρ g v - v ∈ K := by
    intro k
    rw [map_sub,map_sub,← Module.End.mul_apply,← map_mul,h,h,sub_self]
  obtain ⟨y,hy,fix⟩ := Constituent.fixedLift_of_semisimple ss K v hv
  have e : L (ρ 1 (y - v)) = 0 := hy 1
  rw [map_sub,map_sub,h,fix,kill y fix] at e
  exact zero_ne_one (sub_eq_zero.mp e)

private structure Coeff (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  ρ : Representation ℂ (Ordered r 4) V
  ss : ρ.IsSemisimpleRepresentation
  v : V
  L : Module.Dual ℂ V
  kill : ∀ x, (∀ g, ρ g x = x) → L x = 0

private def coeff (c : Coeff r V) (g : G) := c.L (c.ρ g c.v)

private theorem independent (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :
    (1 : Ordered r 4 → ℂ) ∉ Submodule.span ℂ (Set.range (coeff (r := r) (V := V))) := by
  intro h
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let σ := fun i : a.support => i.val.ρ
  let L : Module.Dual ℂ (a.support → V) :=
    ∑ i : a.support, a i.val • (i.val.L.comp (LinearMap.proj i))
  apply constant_coefficient (combine_ss σ (fun i => i.val.ss)) L _ (fun i => i.val.v)
  · intro g
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply]
    have eq := congrFun ha g
    rw [Finsupp.sum,← Finset.sum_attach,Finset.sum_apply] at eq
    exact eq
  · intro y fix
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [i.val.kill (y i) (fun g => congrFun (fix g) i),smul_zero]

/-- The scalar functional is only required to be invariant on matrix coefficients. -/
private theorem scalar_average (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :
    ∃ μ : Module.Dual ℂ (Ordered r 4 → ℂ), μ 1 = 1 ∧ ∀ (c : Coeff r V), μ (coeff c) = 0 := by
  obtain ⟨f,hf,h⟩ := Submodule.exists_le_ker_of_notMem (independent r V)
  refine ⟨(f 1)⁻¹ • f,inv_mul_cancel₀ hf,fun c => ?_⟩
  have e : f (coeff c) = 0 := h (Submodule.subset_span ⟨c,rfl⟩)
  rw [LinearMap.smul_apply,e,smul_zero]

theorem turnPair_involutive (r : ℕ) : Function.Involutive (turnPair r) := by
  intro g
  have hg : g ∈ Subgroup.closure (insert (zero r) (insert (one r) ∅)) := by
    rw [generate]; trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with (rfl|rfl|he)
    · rw [(turnPair_endpoints r).1,(turnPair_endpoints r).2]
    · rw [(turnPair_endpoints r).2,(turnPair_endpoints r).1]
    · exact he.elim
  | one => rw [map_one,map_one]
  | mul g h _ _ a b => rw [map_mul,map_mul,a,b]
  | inv g _ a => rw [map_inv,map_inv,a]

variable [FiniteDimensional ℂ V]

private def integrate (μ : Module.Dual ℂ (Ordered r 4 → ℂ)) (b : Ordered r 4 → V) : V :=
  (Module.evalEquiv ℂ V).symm {
    toFun := fun L => μ (fun g => L (b g))
    map_add' := fun L K => map_add μ (fun g => L (b g)) (fun g => K (b g))
    map_smul' := fun a L => map_smul μ a (fun g => L (b g)) }

private theorem integrate_apply (μ : Module.Dual ℂ (Ordered r 4 → ℂ)) (b : Ordered r 4 → V) (L : Module.Dual ℂ V) :
    L (integrate μ b) = μ (fun g => L (b g)) :=
  Module.apply_evalEquiv_symm_apply ℂ V L _

private theorem dual_ext {x y : V} (h : ∀ L : Module.Dual ℂ V, L x = L y) : x = y :=
  (Module.evalEquiv ℂ V).injective (LinearMap.ext h)

structure Average (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  val : (Ordered r 4 → V) →ₗ[ℂ] V
  const : ∀ x, val (fun _ => x) = x
  natural : ∀ (L : Module.End ℂ V) b, L (val b) = val (fun g => L (b g))
  swap : ∀ b, val (fun g => b (turnPair r g)) = val b
  fixed : ∀ (ρ : Representation ℂ (Ordered r 4) V), ρ.IsSemisimpleRepresentation →
    ∀ x g, ρ g (val (fun h => ρ h x)) = val (fun h => ρ h x)

theorem average_exists (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : Nonempty (Average r V) := by
  obtain ⟨μ,hμ,kill⟩ := scalar_average r V
  let I : (Ordered r 4 → V) →ₗ[ℂ] V := {
    toFun := integrate μ
    map_add' := fun b c => dual_ext fun L => by
      rw [map_add,integrate_apply,integrate_apply,integrate_apply]
      simp only [Pi.add_apply,map_add]
      exact map_add μ (fun g => L (b g)) (fun g => L (c g))
    map_smul' := fun a b => dual_ext fun L => by
      rw [map_smul,integrate_apply,integrate_apply]
      simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
      exact map_smul μ a (fun g => L (b g)) }
  have ic (x : V) : I (fun _ => x) = x := by
    apply dual_ext
    intro L
    rw [show I (fun _ => x) = integrate μ (fun _ => x) from rfl,integrate_apply]
    have e : (fun _ : Ordered r 4 => L x) = L x • (1 : Ordered r 4 → ℂ) := by ext; simp
    rw [e]
    rw [map_smul,hμ,smul_eq_mul,mul_one]
  have inat (L : Module.End ℂ V) (b : Ordered r 4 → V) : L (I b) = I (fun g => L (b g)) := by
    apply dual_ext
    intro K
    exact (integrate_apply μ b (K.comp L)).trans (integrate_apply μ _ K).symm
  have fix (ρ : Representation ℂ (Ordered r 4) V) (s : ρ.IsSemisimpleRepresentation) (x : V) (g : Ordered r 4) :
      ρ g (I (fun h => ρ h x)) = I (fun h => ρ h x) := by
    apply dual_ext
    intro L
    let c : Coeff r V := ⟨ρ,s,x,L.comp (ρ g) - L, fun y hy => by
      rw [LinearMap.sub_apply,LinearMap.comp_apply,hy,sub_self]⟩
    apply sub_eq_zero.mp
    exact (integrate_apply μ (fun h => ρ h x) c.L).trans (kill c)
  let T : Module.End ℂ (Ordered r 4 → V) := {
    toFun := fun b g => b (turnPair r g)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let A := (2 : ℂ)⁻¹ • (I + I.comp T)
  have av (b : Ordered r 4 → V) : A b = (2 : ℂ)⁻¹ • (I b + I (fun g => b (turnPair r g))) := rfl
  refine ⟨A,?_,?_,?_,?_⟩
  · intro x
    rw [av,ic]
    module
  · intro L b
    rw [av,av,map_smul,map_add,inat,inat]
  · intro b
    rw [av,av]
    rw [show (fun g => b (turnPair r (turnPair r g))) = b from
      funext fun g => congrArg b (turnPair_involutive r g),add_comm]
  · intro ρ s x g
    obtain ⟨k,rfl⟩ := turnPair_surjective r g
    rw [av,map_smul,map_add,fix ρ s]
    exact congrArg (fun z => (2 : ℂ)⁻¹ • (I (fun h => ρ h x) + z))
      (fix (reversed (fun _ : Unit => ρ) ()) (ss_reverse _ _ s) x k)

end CatLib.Frobenius.Sphere.Four
