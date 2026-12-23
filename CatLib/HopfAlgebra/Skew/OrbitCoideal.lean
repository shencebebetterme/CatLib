/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:38:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Skew.Orbit
public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Center

/-! # Orbit differences and a right coideal acting by scalars -/

@[expose] public section
noncomputable section
namespace CatLib.SkewHopf.Functions
open SkewMonoidAlgebra Coalgebra HopfAlgebra FiniteDual
open scoped TensorProduct Classical FiniteFunctions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
open CategoryTheory FiniteModuleRep
variable (k : Type u) [Field k] {F G : Type u} [Group F] [Group G] [MulDistribMulAction F G]
variable [Finite F] [Finite G] (p : G)
local notation "H" => SkewMonoidAlgebra (G → k) F

local notation "X" => orbit k (F := F) p

/-- The function sector as a subalgebra of the smash product. -/
def functions : (G → k) →ₐ[k] (H) where
  toFun := single 1
  map_one' := rfl
  map_zero' := single_zero_right _
  map_add' _ _ := single_add ..
  map_mul' _ _ := by rw [single_mul_single,one_smul,one_mul]
  commutes' _ := rfl

/-- Functions constant on left translates of each right shift of the orbit. -/
def shifts (F : Type u) [Group F] [MulDistribMulAction F G] : Subalgebra k (G → k) where
  carrier := {a | ∀ (f : F) (x : G), a (f • p * x) = a (p*x)}
  algebraMap_mem' _ _ _ := rfl
  one_mem' _ _ := rfl
  zero_mem' _ _ := rfl
  add_mem' ha hb f x := congrArg₂ (· + ·) (ha f x) (hb f x)
  mul_mem' ha hb f x := congrArg₂ (· * ·) (ha f x) (hb f x)

def shiftAlgebra : Subalgebra k (H) := (shifts k p F).map (functions k)
local notation "S" => shiftAlgebra k (F := F) p

omit [Finite F] in
theorem shift_coideal : IsRightCoidealSubalgebra (S) := by
  rintro _ ⟨a,ha,rfl⟩
  have hΔ : comul (R := k) (functions k (F := F) a) =
      TensorProduct.map (place k (1 : F)) (place k 1) (comul a) := comul_single k 1 a
  let : CoalgebraStruct k (G → k) := (FiniteFunctions.bialgebra (k := k) (M := G)).toCoalgebraStruct
  let := Fintype.ofFinite G
  let r (y x : G) := a (x*y)
  let e (y x : G) : k := if x = y then 1 else 0
  have coproduct : comul (R := k) a = ∑ y : G, r y ⊗ₜ[k] e y := by
    apply FiniteFunctions.tensor_ext
    intro x z
    rw [FiniteFunctions.comul_apply,_root_.map_sum]
    simp [pair_tmul,FiniteFunctions.ev,e,r]
  have mem (y : G) : functions k (F := F) (r y) ∈ (S) := by
    refine ⟨r y,?_,rfl⟩
    intro f x
    exact (congrArg a (mul_assoc (f • p) x y)).trans
      ((ha f (x*y)).trans (congrArg a (mul_assoc p x y).symm))
  refine ⟨∑ y : G, (⟨_,mem y⟩ : ↥(S)) ⊗ₜ[k] (functions k (e y)),?_⟩
  erw [hΔ,coproduct,_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [TensorProduct.map_tmul,TensorProduct.map_tmul]
  rfl

theorem shift_le : (S) ≤ rightCenter (X) := by
  apply (rightCenter.le_iff_scalar (shift_coideal k p)).mpr
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨a p,LinearMap.ext fun v => ?_⟩
  change ((X).ρ (single (1 : F) a) v : F → k) = _
  funext t
  rw [orbit_single,inv_one,one_mul]
  have ht : a (t • p) = a p := by simpa using ha t 1
  rw [ht]
  rfl

omit [Finite F] [Finite G] in
theorem shift_not_central (a : G → k) (ha : a ∈ shifts k p F) (f : F) (x : G)
    (ne : a (f • x) ≠ a x) : ¬ (S) ≤ Subalgebra.center k (H) := by
  intro h
  have m : single (1 : F) a ∈ (S) := ⟨a,ha,rfl⟩
  have eq := Subalgebra.mem_center_iff.mp (h m) (single f 1)
  rw [single_mul_single,single_mul_single,mul_one,one_mul,one_smul,one_mul,mul_one] at eq
  have w := congrFun (single_injective _ eq) (f • x)
  rw [pullback_apply,inv_smul_smul] at w
  exact ne w.symm

end CatLib.SkewHopf.Functions
