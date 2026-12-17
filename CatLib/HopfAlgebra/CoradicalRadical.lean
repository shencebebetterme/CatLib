/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:10:17 +08:00
-/
module

public import CatLib.HopfAlgebra.CoradicalInjection
public import CatLib.HopfAlgebra.FiniteComodule
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The Jacobson radical of the dual of a coalgebra (EGNO 1.13.5)

We work with the convolution algebra of the full dual. The regular coaction
makes the coalgebra a module over it. Contraction by a radical element lowers
the coradical filtration, so equality of the first two stages propagates to
all stages. The filtration is exhaustive even in infinite dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Function WithConv TensorProduct finiteRational
open scoped Classical

universe u v w
variable {k : Type w} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
  {V : Type u} [AddCommGroup V] [Module k V]
local notation "ConvDual" => WithConv (C →ₗ[k] k)

namespace RightCoaction

variable (ρ : RightCoaction k C V)

/-- The action of the dual algebra on a right comodule, allowing arbitrary
dimensions and independent universes for scalars, coalgebra and comodule. -/
@[instance_reducible] def dualModule : Module ConvDual V where
  smul a x := contract V a.ofConv (ρ.coact x)
  one_smul x := by
    have h := LinearMap.congr_fun ρ.counit x
    change TensorProduct.rid k V ((Coalgebra.counit (R := k)).lTensor V (ρ.coact x)) = x
    rw [show (Coalgebra.counit (R := k)).lTensor V (ρ.coact x) = x ⊗ₜ[k] (1 : k) from h]
    simp
  mul_smul a b x := by
    have h := LinearMap.congr_fun ρ.coassoc x
    change TensorProduct.assoc k V C C (ρ.coact.rTensor C (ρ.coact x)) =
      (Coalgebra.comul (R := k)).lTensor V (ρ.coact x) at h
    change contract V (toConv a.ofConv * toConv b.ofConv).ofConv (ρ.coact x) = _
    rw [← convolution_contract, ← h, LinearEquiv.symm_apply_apply, contract_rTensor]
    rfl
  smul_add a x y := map_add ((contract V a.ofConv).comp ρ.coact) x y
  smul_zero a := map_zero ((contract V a.ofConv).comp ρ.coact)
  add_smul a b x := contract_add a.ofConv b.ofConv _
  zero_smul x := by
    change contract V (0 : C →ₗ[k] k) (ρ.coact x) = 0
    generalize ρ.coact x = z
    induction z <;> simp_all

theorem dualModule_tower :
    letI := ρ.dualModule
    IsScalarTower k ConvDual V := by
  let := ρ.dualModule
  constructor
  intro t a x
  exact contract_smul t a.ofConv (ρ.coact x)

end RightCoaction

namespace Coradical

variable (k C)

/-- We use the regular action only within proofs about coalgebra elements. -/
abbrev regularModule : Module ConvDual C := (RightCoaction.regular k C).dualModule

attribute [local instance] regularModule

theorem regularTower : IsScalarTower k ConvDual C :=
  (RightCoaction.regular k C).dualModule_tower

attribute [local instance] regularTower

variable {k C}

/-- Pairing after contraction is convolution, with the acting element on the right. -/
theorem eval_smul (a b : ConvDual) (x : C) :
    a.ofConv (b • x) = (a * b).ofConv x := by
  let r := Coalgebra.Repr.arbitrary k x
  rw [r.convMul_apply]
  change a.ofConv (contract C b.ofConv (Coalgebra.comul (R := k) x)) = _
  rw [← r.eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The linear endomorphism associated to an element of the dual algebra. -/
def act (a : ConvDual) : C →ₗ[k] C :=
  (contract C a.ofConv).comp (Coalgebra.comul (R := k))

@[simp] theorem act_apply (a : ConvDual) (x : C) : act a x = a • x := rfl

/-- A contraction by an element of the radical drops one coradical stage. -/
theorem mem_succ_iff (n : ℕ) (x : C) :
    x ∈ coalgebraCoradicalFiltration k C (n + 1) ↔
      ∀ a ∈ Ring.jacobson ConvDual, a • x ∈ coalgebraCoradicalFiltration k C n := by
  simp only [mem_coalgebraCoradicalFiltration, eval_smul]
  rw [Submodule.pow_succ]
  constructor
  · exact fun h a ha b hb => h _ (Ideal.mul_mem_mul hb ha)
  · intro h z hz
    refine Submodule.mul_induction_on hz (fun b hb a ha => h a ha b hb) ?_
    intro a b ha hb
    simp [ha, hb]

end Coradical

open Coradical
attribute [local instance] Coradical.regularModule Coradical.regularTower

variable (k C)

/-- When the first two stages agree, every element already belongs to the
zeroth stage. -/
theorem coalgebraCoradical_zero_eq_top
    (h : coalgebraCoradicalFiltration k C 0 = coalgebraCoradicalFiltration k C 1) :
    coalgebraCoradicalFiltration k C 0 = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨n, hn⟩ := coalgebraCoradicalFiltration_exhaustive k C x
  induction n generalizing x with
  | zero => exact hn
  | succ n ih =>
    rw [h, mem_succ_iff]
    exact fun a ha => ih _ Submodule.mem_top ((mem_succ_iff n x).mp hn a ha)

/-- For an arbitrary coalgebra, equality of the first two coradical stages is
equivalent to vanishing of the Jacobson radical of the full dual algebra. -/
theorem coalgebraCoradical_eq_iff_jacobson :
    coalgebraCoradicalFiltration k C 0 = coalgebraCoradicalFiltration k C 1 ↔
      Ring.jacobson ConvDual = ⊥ := by
  constructor
  · intro eq
    apply bot_unique
    intro a ha
    refine (Submodule.mem_bot _).mpr (WithConv.ext (LinearMap.ext fun x => ?_))
    have hx : x ∈ coalgebraCoradicalFiltration k C 0 := by
      rw [coalgebraCoradical_zero_eq_top k C eq]
      exact Submodule.mem_top
    exact (mem_coalgebraCoradicalFiltration k C 0 x).mp hx a (by
      rwa [Nat.zero_add, Submodule.pow_one])
  · intro h
    refine le_antisymm (coalgebraCoradicalFiltration_mono k C (Nat.zero_le 1)) ?_
    intro x _
    rw [mem_coalgebraCoradicalFiltration, Nat.zero_add, Submodule.pow_one, h]
    rintro a ha
    rw [(Submodule.mem_bot _).mp ha]
    rfl

namespace Coradical

variable {k C}

/-- A maximal left ideal containing an evaluation ideal is the annihilator
of a simple cyclic vector. A functional separating `a` from that ideal can
therefore be chosen as evaluation on a simple submodule of `C`. -/
theorem exists_simple_vector {x : C} (m : Ideal ConvDual) (hm : IsCoatom m)
    (le : evaluationIdeal k x ≤ m) {a : ConvDual} (ha : a ∉ m) :
    ∃ (W : Submodule ConvDual C), IsSimpleModule ConvDual W ∧ ∃ y ∈ W, a.ofConv y ≠ 0 := by
  let N := m.restrictScalars k
  have ne : N.mkQ a ≠ 0 := fun h => ha ((Submodule.Quotient.mk_eq_zero N).mp h)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k ne
  let p := φ.comp N.mkQ
  have van (b : ConvDual) (hb : b ∈ m) : p b = 0 := by
    change φ (Submodule.Quotient.mk b : ConvDual ⧸ N) = 0
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hb, map_zero]
  obtain ⟨y, hy⟩ := exists_eval k x p (fun b hb => van b (le hb))
  have nz : a.ofConv y ≠ 0 := by rw [hy]; exact ne_of_eq_of_ne hφ one_ne_zero
  let f := LinearMap.toSpanSingleton ConvDual C y
  have ml : m ≤ f.ker := by
    intro b hb
    apply (Module.forall_dual_apply_eq_zero_iff k (b • y)).1
    intro g
    change (toConv g).ofConv (b • y) = 0
    rw [eval_smul, hy]
    exact van _ (m.mul_mem_left _ hb)
  have eq : m = f.ker := by
    by_contra ne
    have top := hm.2 _ (lt_of_le_of_ne ml ne)
    have z : f 1 = 0 := LinearMap.mem_ker.mp (by rw [top]; exact Submodule.mem_top)
    have yz : y = 0 := by simpa [f] using z
    exact nz (by rw [yz, map_zero])
  refine ⟨f.range, ?_, y, ⟨1, by simp [f]⟩, nz⟩
  exact f.quotKerEquivRange.isSimpleModule_iff.mp
    (isSimpleModule_iff_isCoatom.mpr (eq ▸ hm))

/-- A functional vanishing on all simple submodules belongs to the Jacobson
radical. Invertibility is tested by dualizing the regular action. -/
theorem mem_jacobson_of_vanishes_on_simples (a : ConvDual)
    (van : ∀ W : Submodule ConvDual C, IsSimpleModule ConvDual W → ∀ y ∈ W, a.ofConv y = 0) :
    a ∈ Ring.jacobson ConvDual := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro b
  let t := b * a + 1
  have inj : Injective (act t) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    by_contra nz
    let f := LinearMap.toSpanSingleton ConvDual C x
    have ne : f.ker ≠ ⊤ := by
      intro h
      have z : f 1 = 0 := LinearMap.mem_ker.mp (by rw [h]; exact Submodule.mem_top)
      exact nz (by simpa [f] using z)
    obtain ⟨m, hm, le⟩ := (eq_top_or_exists_le_coatom f.ker).resolve_left ne
    have sub : evaluationIdeal k x ≤ m := by
      intro r hr
      apply le
      apply (Module.forall_dual_apply_eq_zero_iff k (r • x)).1
      intro g
      change (toConv g).ofConv (r • x) = 0
      rw [eval_smul]
      simpa using hr (toConv g) 1
    have ha : a ∈ m := by
      by_contra h
      obtain ⟨W, hs, y, hy, hne⟩ := exists_simple_vector m hm sub h
      exact hne (van W hs y hy)
    have ht : t ∈ m := le (show f t = 0 from hx)
    have one : (1 : ConvDual) ∈ m := by simpa [t] using sub_mem ht (m.smul_mem b ha)
    exact hm.1 ((Ideal.eq_top_iff_one m).2 one)
  obtain ⟨z, hz⟩ := LinearMap.dualMap_surjective_of_injective inj (1 : ConvDual).ofConv
  have inv : toConv z * t = 1 := by
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    rw [← eval_smul]
    exact LinearMap.congr_fun hz x
  refine ⟨toConv z, (Submodule.mem_bot _).mpr (sub_eq_zero.mpr ?_)⟩
  simpa [t, mul_add, mul_assoc] using inv

/-- A zero Jacobson radical makes the regular comodule semisimple. -/
theorem regular_semisimple_of_jacobson_eq_bot (h : Ring.jacobson ConvDual = ⊥) :
    IsSemisimpleModule ConvDual C := by
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  let S := sSup {W : Submodule ConvDual C | IsSimpleModule ConvDual W}
  by_contra ne
  have proper : S.restrictScalars k ≠ ⊤ := fun ht => ne
    (Submodule.restrictScalars_injective k ConvDual C ht)
  obtain ⟨a, nz, kill⟩ := (S.restrictScalars k).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr proper)
  have mem : toConv a ∈ Ring.jacobson ConvDual :=
    mem_jacobson_of_vanishes_on_simples _ fun W hW y hy => kill (show y ∈ S from
      (le_sSup (s := {W : Submodule ConvDual C | IsSimpleModule ConvDual W}) hW) hy)
  rw [h, Submodule.mem_bot] at mem
  exact nz (congrArg WithConv.ofConv mem)

end Coradical

end CatLib
