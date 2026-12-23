/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:53:03 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.AdjointFormula
public import CatLib.HopfAlgebra.GroupAlgebraIntegral
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! # Adjoint indicators of a finite group algebra -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.GroupWinding
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.PivotalPair
open Coalgebra HopfAlgebra HigherIndicator
open scoped TensorProduct MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

theorem diagonal {h : H} (hh : IsGroupLikeElem k h) (n : ℕ) :
    Cyclic.delta k n h = Cyclic.pure (regular k H) n (fun _ => h) := by
  induction n with
  | zero =>
    change counit (R := k) h * 1 = 1
    rw [hh.counit_eq_one,mul_one]
  | succ n ih =>
    let X := regular k H
    let W := tensorPowerObject X n
    change (tensor X W).ρ h ((1 : H) ⊗ₜ[k] Cyclic.pure X n (fun _ => (1 : H))) =
      h ⊗ₜ[k] Cyclic.pure X n (fun _ => h)
    rw [tensor_ρ_apply_tmul,hh.comul_eq_tmul_self]
    change (h * 1) ⊗ₜ[k] Cyclic.delta k n h = _
    rw [mul_one,ih]

omit [FiniteDimensional k H] in
theorem conjugate {h : H} (hh : IsGroupLikeElem k h) (x : H) :
    adjointAverage (ℛ k h) x = h * (x * antipode k h) := by
  let f := LinearMap.mul' k H ∘ₗ (LinearMap.mulLeft k x ∘ₗ antipode k).lTensor H
  have e := congrArg f hh.comul_eq_tmul_self
  rw [← (ℛ k h).eq,map_sum] at e
  exact e

variable {G : Type u} [Group G] [Fintype G]
local notation "B" => MonoidAlgebra k G
local notation "C" => FiniteModuleRep k (B)
local notation "ι" => MonoidAlgebra.of k G
local instance : RigidCategory (FiniteModuleRep k (MonoidAlgebra k G)) :=
  FiniteModuleRep.rigidCategory (finite_antipode_bijective k (B))
variable {I : FiniteModuleRep k (MonoidAlgebra k G) ⥤ Center (FiniteModuleRep k (MonoidAlgebra k G))}
    (a : Center.forget _ ⊣ I)
local notation "A" => adjoint a

variable (k) in
omit [Fintype G] in
theorem grouplike (g : G) : IsGroupLikeElem k ((ι) g) := MonoidAlgebra.isGroupLikeElem_of ..

variable (k G) in
omit [Fintype G] in
theorem involutive (h : MonoidAlgebra k G) : antipode k (antipode k h) = h := by
  have e : antipode k («A» := MonoidAlgebra k G) ∘ₗ antipode k = LinearMap.id := by
    apply (MonoidAlgebra.basis G k).ext
    intro g
    change antipode k (antipode k (MonoidAlgebra.single g (1 : k))) = MonoidAlgebra.single g 1
    simp
  exact LinearMap.congr_fun e h

theorem canonical : bidualAutomorphism (A).lift = 1 := by
  apply LinearEquiv.ext
  intro x
  apply (Adjoint.coordinates a).injective
  exact (Adjoint.pivotal_value a x).trans (involutive k G _)

theorem chi (g : G) :
    Cyclic.chi (A).obj ((ι) g) = (Nat.card {x : G // g * x = x * g} : k) := by
  let b := MonoidAlgebra.basis G k
  let e := Adjoint.coordinates a
  let f := e.conj ((A).obj.ρ ((ι) g))
  have p (x : G) : f (b x) = b (g * x * g⁻¹) := by
    change e ((A).obj.ρ ((ι) g) (e.symm (b x))) = _
    erw [Adjoint.action,e.apply_symm_apply,conjugate (grouplike k g)]
    change (ι) g * ((ι) x * antipode k ((ι) g)) = (ι) (g * x * g⁻¹)
    rw [map_mul,map_mul,mul_assoc]
    change _ * (_ * antipode k (MonoidAlgebra.single g (1 : k))) = _
    rw [MonoidAlgebra.antipode_single,antipode_one]
    rfl
  erw [Cyclic.chi,← LinearMap.trace_conj' _ e,LinearMap.trace_eq_matrix_trace k b]
  change (LinearMap.toMatrix b b f).trace = _
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,p,Module.Basis.repr_self,
    Finsupp.single_apply,mul_inv_eq_iff_eq_mul]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem component (m : ℕ) (r : ℤ) (g : G) :
    Cyclic.products r (Cyclic.chi (A).obj) (fun _ : Fin (m+1) => (ι) g) =
      (Nat.card {x : G // g ^ Cyclic.period (m+1) r * x =
        x * g ^ Cyclic.period (m+1) r} : k) ^ Cyclic.count (m+1) r := by
  simp only [Cyclic.products,List.ofFn_const,List.prod_replicate,← map_pow,chi,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Corollary 7.5 for every field in which the group order is invertible. -/
theorem formula (hn : (Fintype.card G : k) ≠ 0) (m : ℕ) (r : ℤ) :
    positive k (A) m r = (Fintype.card G : k)⁻¹ *
      ∑ g : G, (Nat.card {x : G // g ^ Cyclic.period (m+1) r * x =
        x * g ^ Cyclic.period (m+1) r} : k) ^ Cyclic.count (m+1) r := by
  let t : B := (Fintype.card G : k)⁻¹ • ∑ g : G, (ι) g
  let ε₀ := Bialgebra.counitAlgHom k (B)
  have ht : t ∈ leftIntegrals ε₀ :=
    (leftIntegrals ε₀).smul_mem _ (groupAlgebra_sum_mem_integrals k G).1
  have norm : ε₀ t = 1 := by
    have e (g : G) : ε₀ ((ι) g) = 1 := (grouplike k g).counit_eq_one
    simp only [t,map_smul,map_sum,e,smul_eq_mul,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,inv_mul_cancel₀ hn]
  let b := Module.finBasis k (A).obj.V
  rw [Cyclic.formula _ (canonical a) ht norm b]
  have h : Cyclic.delta k (m+1) t =
      (Fintype.card G : k)⁻¹ • ∑ g : G, Cyclic.delta k (m+1) ((ι) g) := by
    simp only [t,Cyclic.delta,map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply]
  rw [h,map_smul,map_sum,smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [diagonal (grouplike k g),Cyclic.cycles_pure,component]

end CatLib.HopfIndicator.GroupWinding
