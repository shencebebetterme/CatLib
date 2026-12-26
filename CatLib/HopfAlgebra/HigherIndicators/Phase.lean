/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:24:08 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.HigherIndicators.ScalarActions
public import CatLib.TensorCategory.Reconstruction.Comparison

/-! # Constructing the scalar grouplike of any return phase -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Limits Coalgebra FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k (C) := semisimpleFusion k H
variable [Fintype (SimpleClass (FiniteModuleRep k H))]

variable (X : FiniteModuleRep k H)
local notation "B" => fusionBasedRingData («C» := FiniteModuleRep k H) k
local notation "b" => fusionClassBasis («C» := FiniteModuleRep k H) k
local notation "x₀" => fusionObjectClass k X
local notation "P" => tensorPowerObject X
local notation "G" => FiniteModuleRep.forget k H
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "E" => image k (S)
local notation "F" => fiber k (S)
local notation "p" => BasedRingData.returnPeriod (B) (x₀)

def action : (E) →ₐ[k] Module.End k X.V :=
  FiberEnd.evaluationAction k (F) ⟨X,mem k X⟩

theorem action_quotient (a : H) : action k X ((Q) a) = X.ρ a := rfl

theorem quotient_unique {a c : E} (ha : IsGroupLikeElem k a) (hc : IsGroupLikeElem k c)
    {z : k} (ea : action k X a = z • 1) (ec : action k X c = z • 1) : a = c := by
  obtain ⟨a,rfl⟩ := quotient_surjective k (S) a
  obtain ⟨c,rfl⟩ := quotient_surjective k (S) c
  apply quotient_ext
  rintro i ⟨n,hn⟩
  exact (simple_scalar k X hn (power_scalar k X ha ea n)).trans
    (simple_scalar k X hn (power_scalar k X hc ec n)).symm

theorem central {a : E} (ha : IsGroupLikeElem k a) {z : k} (ea : action k X a = z • 1)
    (c : E) : Commute a c := by
  obtain ⟨a,rfl⟩ := quotient_surjective k (S) a
  obtain ⟨c,rfl⟩ := quotient_surjective k (S) c
  change (Q) a * (Q) c = (Q) c * (Q) a
  rw [← map_mul,← map_mul]
  apply quotient_ext
  rintro i ⟨n,hn⟩
  rw [map_mul,map_mul,simple_scalar k X hn (power_scalar k X ha ea n),smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one]

theorem scalar_root {a : E} (ha : IsGroupLikeElem k a) {z : k}
    (ea : action k X a = z • 1) : z ^ (p) = 1 := by
  obtain ⟨a,rfl⟩ := quotient_surjective k (S) a
  rw [← orderOf_dvd_iff_pow_eq_one,(B).dvd_period]
  intro n hn
  rw [orderOf_dvd_iff_pow_eq_one]
  let u₀ := fusionUnitClass («C» := FiniteModuleRep k H) k
  rw [(B).tau_eq_unit_coord (u := u₀) (fusionClassBasis_unit k)] at hn
  have e := simple_scalar k X (i := u₀) hn (power_scalar k X ha ea n)
  have r := inherits k (fusionUnitClassRepIso k).inv e
  have eq := DFunLike.congr_fun r (1 : k)
  change counit (R := k) a * 1 = z ^ n * 1 at eq
  rw [(counit_restrict k (S) a).symm.trans ha.counit_eq_one,mul_one,mul_one] at eq
  exact eq.symm

theorem phase_exists {z : k} (hz : z ^ (p) = 1) :
    ∃ a : E, IsGroupLikeElem k a ∧ action k X a = z • 1 := by
  let r (i : SimpleClass (C)) := if h : (S).mem i then z ^ h.choose else 0
  have val (i : SimpleClass (C)) (n : ℕ) (hi : (b).repr ((x₀)^n) i ≠ 0) : r i = z^n := by
    have s : (S).mem i := ⟨n,hi⟩
    rw [show r i = _ from dite_eq_left s]
    exact pow_eq_pow_of_modEq ((B).returns_modEq (fusionBasedRingData_isFusion k).2
      (fusionObjectClass_nonneg k X) s.choose_spec hi) hz
  obtain ⟨a,ea⟩ := (simpleBlocks k H).surjective (fun i => r i • 1)
  have e (i : SimpleClass (C)) : i.rep.ρ a = r i • 1 := by
    apply LinearMap.ext
    intro v
    rw [← simpleBlocks_apply k H,ea]
  have scalar (Y : C) (n : ℕ) (hy : ∀ i : SimpleClass (C), (∃ f : i.rep ⟶ Y, f ≠ 0) →
      (b).repr ((x₀)^n) i ≠ 0) : Y.ρ a = z^n • 1 := by
    apply linear_ext k (Y := Y)
    intro i f hf v
    rw [← f.comm,e,val i n (hy i ⟨f,hf⟩),LinearMap.smul_apply,Module.End.one_apply,map_smul]
    rfl
  refine ⟨(Q) a,groupLike_of_simple k X ?_ ?_,?_⟩
  · have w := scalar ((P) 0) 0 (fun i => (tensorPower_coeff_iff k X i 0).mpr)
    have g := DFunLike.congr_fun w (1 : k)
    change counit (R := k) a * 1 = z^0 * 1 at g
    simpa using g
  · rintro i j ⟨m,hm⟩ ⟨n,hn⟩ v w
    have eq := scalar (i.rep ⊗ j.rep) (m+n) (by
      intro l hl
      refine (B).occurs_pow_add (fusionObjectClass_nonneg k X) hm hn ?_
      change (b).repr ((b) i * (b) j) l ≠ 0
      rw [fusionClassBasis_mul_coeff]
      exact Int.natCast_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr hl).ne')
    change (i.rep ⊗ j.rep).ρ a _ = _
    rw [eq,e,e,val i m hm,val j n hn,pow_add]
    change (z^m*z^n) • (v ⊗ₜ[k] w) = (z^m • v) ⊗ₜ[k] (z^n • w)
    rw [← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]
  · rw [action_quotient]
    simpa using scalar X 1 (fun i hi => by
      rw [pow_one]
      change (B).basis.repr (x₀) i ≠ 0
      rw [fusionObjectClass_coord]
      exact Int.natCast_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr hi).ne')

end CatLib.HopfImage
