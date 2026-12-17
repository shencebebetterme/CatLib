/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:09:15 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Pairing
public import CatLib.Modular.WZW.TypeE8Fusion
public import CatLib.Modular.WZW.ProbeBalancing
public import CatLib.Modular.WZW.FundamentalSeparation

/-! # Comparing folded E₈ multiplicities with the Verlinde product -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k
open Finset

namespace Row
variable {hk} {a : Weight E₈ k} (r : Row hk a)


/-- The contribution at the base label includes the trace of the outer
indecomposable, if present. -/
def diff (x : W) : ℂ :=
  (a.qdim : ℂ) * (∑ i, if r.label i = x then E₈.probeValue k (r.obj i) 0 else 0) -
  E₈.probeValue k a.integrableModule 0 *
    ∑ c : L, if closedLabel c = x then E₈.verlinde k (V) a c * (c.qdim : ℂ) else 0

theorem star_diff (x : W) : star (r.diff x) = r.diff x := by
  have real (z : ℝ) : star (z : ℂ) = z := Complex.conj_ofReal z
  simp only [diff,star_sub,star_mul',star_sum,apply_ite star,star_zero,
    star_probeValue_zero,verlinde_real,real]

theorem compare {g : (Fin E₈.rank → ℕ) → ℂ} (hg : g ∈ E₈.probeSpace k) :
    (a.qdim : ℂ) * (∑ i, E₈.probeValue k (r.obj i) 0 * g (r.label i).val) =
      E₈.probeValue k a.integrableModule 0 *
        ∑ d : L, (E₈.verlinde k (V) a d * (d.qdim : ℂ)) * g d.val := by
  have hb := adjoint_character hk
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c,hc,rfl⟩ := hg
    rw [r.probe_product c]
    simp_rw [E₈.probeValue_integrable k c,E₈.probeValue_integrable k (V),
      fun d => c.actualCharacter_eq d hc,(V).actualCharacter_eq c hb]
    rw [E₈.verlinde_probe_product]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,hy]
  | smul z x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm _ z,← mul_sum,mul_left_comm _ z,hx]

theorem test {g : (Fin E₈.rank → ℕ) → ℂ} (hg : g ∈ E₈.probeSpace k) :
    (fun x : W => g x.val) ∈ tests r.diff := by
  change ∑ x, r.diff x * g x.val = 0
  simp only [diff,sub_mul,sum_sub_distrib,mul_assoc,sum_mul,ite_mul,zero_mul,← mul_sum]
  rw [sum_comm, sum_comm (s := univ (α := W))]
  simp only [sum_ite_eq,mem_univ,ite_true,sub_eq_zero]
  simpa only [mul_assoc,closedLabel] using r.compare hg

theorem test_one : (1 : W → ℂ) ∈ tests r.diff := r.test (E₈.one_mem_probeSpace k)

theorem test_adjoint :
    (fun x : W => E₈.probeValue k (V).integrableModule x.val) ∈ tests r.diff :=
  r.test (mem_probeSpace (V) (adjoint_character hk))

end Row

end CatLib.WZW.TypeE8
