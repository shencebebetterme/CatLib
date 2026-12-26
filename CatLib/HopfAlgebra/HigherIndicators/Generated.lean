/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:21:08 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.HigherIndicators.HopfImage

/-! # The Hopf image of a finite representation -/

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

/-- Simple constituents of arbitrary tensor powers, including degree zero. -/
def generated : ClosedSimpleClasses k (C) := ClosedSimpleClasses.ofTensorClosed k
    (fun i => ∃ n : ℕ, (b).repr ((x₀) ^ n) i ≠ 0)
    (by
      refine ⟨0, ?_⟩
      rw [pow_zero, ← show (b) (fusionUnitClass k) = 1 from fusionClassBasis_unit k]
      simp)
    (by
      rintro i j l ⟨m, hm⟩ ⟨n, hn⟩ hc
      refine ⟨m+n, (B).occurs_pow_add (fusionObjectClass_nonneg k X) hm hn ?_⟩
      change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l ≠ 0
      rw [fusionClassBasis_mul_coeff]
      exact Int.natCast_ne_zero.mpr hc)

local notation "S" => generated k X
local notation "Q" => quotient k (S)

theorem power_mem (n : ℕ) : (S).property ((P) n) :=
  fun i h => ⟨n,(tensorPower_coeff_iff k X i n).mpr h⟩

theorem mem : (S).property X := by
  intro i hi
  refine ⟨1, ?_⟩
  rw [pow_one]
  change (B).basis.repr (x₀) i ≠ 0
  rw [fusionObjectClass_coord]
  exact Int.natCast_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr hi).ne'

omit [Fintype (SimpleClass (FiniteModuleRep k H))] [IsAlgClosed k] in
theorem linear_ext {Y : C} {W : Type u} [AddCommGroup W] [Module k W] {f g : Y.V →ₗ[k] W}
    (h : ∀ (i : SimpleClass (C)) (a : i.rep ⟶ Y), a ≠ 0 →
      ∀ y : i.rep.V, f (a.hom.hom y) = g (a.hom.hom y)) : f = g := by
  suffices ModuleCat.ofHom f = ModuleCat.ofHom g from congrArg ModuleCat.Hom.hom this
  apply Semisimple.map_ext_simple (G) (semisimpleModules k H Y)
  intro i a
  by_cases ha : a = 0
  · simp [ha]
  exact ModuleCat.hom_ext (LinearMap.ext (h i a ha))

omit [Fintype (SimpleClass (FiniteModuleRep k H))] [IsAlgClosed k] [IsSemisimpleRing H]
    [FiniteDimensional k H] in
theorem inherits {Y Z : C} (f : Y ⟶ Z) [Mono f] {a : H} {z : k}
    (h : Z.ρ a = z • 1) : Y.ρ a = z • 1 := by
  apply LinearMap.ext
  intro y
  apply (ModuleCat.mono_iff_injective ((G).map f)).mp inferInstance
  change f.hom.hom (Y.ρ a y) = f.hom.hom (z • y)
  rw [f.comm,h,map_smul]
  rfl

theorem simple_scalar {a : H} {i : SimpleClass (C)} {n : ℕ} {z : k}
    (hi : (b).repr ((x₀)^n) i ≠ 0) (h : ((P) n).ρ a = z • 1) :
    i.rep.ρ a = z • 1 := by
  obtain ⟨f,hf⟩ := (tensorPower_coeff_iff k X i n).mp hi
  let := mono_of_nonzero_from_simple hf
  exact inherits k f h

theorem quotient_ext {a c : H}
    (h : ∀ i : SimpleClass (C), (S).mem i → i.rep.ρ a = i.rep.ρ c) :
    (Q) a = (Q) c := by
  apply FiberEnd.ext k (fiber k (S))
  intro Y y
  suffices Y.obj.ρ a = Y.obj.ρ c from DFunLike.congr_fun this y
  apply linear_ext k (Y := Y.obj)
  intro i f hf v
  rw [← f.comm,← f.comm,h i (Y.property i ⟨f,hf⟩)]

theorem kernel (a : H) : (Q) a = 0 ↔ ∀ n, ((P) n).ρ a = 0 := by
  constructor
  · intro h n
    exact congrArg (fun t : image k (S) => (t.asHom.app ⟨(P) n,HopfImage.power_mem k X n⟩).hom) h
  · intro h
    rw [← map_zero (Q)]
    apply quotient_ext
    rintro i ⟨n,hn⟩
    rw [map_zero]
    simpa using simple_scalar k X (a := a) (z := 0) hn (by rw [h,zero_smul])

end CatLib.HopfImage
