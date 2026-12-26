/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:58:46 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Powers
public import CatLib.HopfAlgebra.FiniteModuleRep.Block
public import CatLib.HopfAlgebra.GroupLikeEmbedding
public import CatLib.FusionRing.Grading.PeriodicScalars
public import Mathlib.LinearAlgebra.Lagrange

/-! # Interpolation of scalar actions in the Hopf image -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Coalgebra FiniteModuleRep
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance interpolationFusion : FusionCategory k (C) := semisimpleFusion k H
variable (X : FiniteModuleRep k H)
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "E" => image k (S)
local notation "P" => tensorPowerObject X
local notation "Γ" => scalars k X
local notation "J" => groupLikeSubgroupMap k (E) (Γ)

local notation "B" => fusionBasedRingData («C» := FiniteModuleRep k H) k
local notation "p" => BasedRingData.returnPeriod (B) (fusionObjectClass k X)

theorem scalar_basis (g : Γ) :
    (J) (MonoidAlgebra.basis (Γ) k g) = g.val.val := by
  simp [groupLikeSubgroupMap,MonoidAlgebra.basis]

variable [Nontrivial X.V]

theorem periodic_action {a : H} {f : ℕ → k} (h : ∀ n, ((P) n).ρ a = f n • 1) :
    Function.Periodic f (p) := by
  apply BasedRingData.periodic_of_common (B) (fusionBasedRingData_isFusion k).2
    (fusionObjectClass_nonneg k X) f (fp_pos k X)
  intro m n i hm hn
  let := fiber_nontrivial (Simple.not_isZero i.rep)
  apply smul_left_injective k (one_ne_zero (α := Module.End k i.rep.V))
  exact (simple_scalar k X hm (h m)).symm.trans (simple_scalar k X hn (h n))

open Polynomial in
/-- An element acting by a scalar on every tensor power is a polynomial
in a scalar grouplike in the Hopf image. -/
theorem scalar_image [CharZero k] {a : H}
    (h : ∀ n : ℕ, ∃ z : k, ((P) n).ρ a = z • 1) : (Q) a ∈ Set.range (J) := by
  choose f hf using h
  have per := periodic_action k X hf
  have nz : NeZero (p) := ⟨period_positive k X⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (p)
  let u : rootsOfUnity (p) k := ⟨Units.mk0 z (hz.ne_zero (period_positive k X)),
    (mem_rootsOfUnity _ _).mpr (Units.ext hz.pow_eq_one)⟩
  let g := rootMap k X u
  obtain ⟨b,hb⟩ := quotient_surjective k (S) g.val.val
  have gb : IsGroupLikeElem k ((Q) b) := hb.symm ▸ g.val.isGroupLikeElem_val
  have s : X.ρ b = z • 1 := by rw [← action_quotient k X,hb]; exact rootMap_apply k X u
  let v := fun i : Fin (p) => z ^ i.val
  let t := Lagrange.interpolate Finset.univ v (fun i => f i.val)
  have val (n : ℕ) : eval (z ^ n) t = f n := by
    let i : Fin (p) := ⟨n % (p),Nat.mod_lt _ (Nat.pos_of_ne_zero nz.out)⟩
    have e : v i = z ^ n := by
      change z ^ (n % (p)) = _
      rw [hz.eq_orderOf,pow_mod_orderOf]
    have a : Function.Injective v := fun x y eq => Fin.ext (hz.pow_inj x.isLt y.isLt eq)
    have b : f i.val = f n := by
      have w := per.nat_mul (n / (p)) (n % (p))
      rw [Nat.cast_id,mul_comm,Nat.mod_add_div] at w
      exact w.symm
    rw [← e]
    exact (Lagrange.eval_interpolate_at_node _ a.injOn (Finset.mem_univ i)).trans b
  refine ⟨aeval (MonoidAlgebra.basis (Γ) k g) t,?_⟩
  rw [← aeval_algHom_apply,scalar_basis,← hb,aeval_algHom_apply]
  apply quotient_ext
  rintro i ⟨n,hn⟩
  apply (simple_scalar k X hn _).trans (simple_scalar k X hn (hf n)).symm
  rw [← aeval_algHom_apply,power_scalar k X gb s,← Algebra.algebraMap_eq_smul_one,
    aeval_algebraMap_apply_eq_algebraMap_eval,val,Algebra.algebraMap_eq_smul_one]

end CatLib.HopfImage
