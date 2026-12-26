/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:12:27 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.CenterIndex
public import CatLib.HopfAlgebra.Functions.Fourier

/-! # The Hopf center of a semisimple Hopf algebra with a faithful simple module

Faithfulness means tensor generation, or equivalently trivial left kernel.
The Hopf image is the original Hopf algebra, so the scalar subgroup
of its group-likes gives the largest central Hopf subalgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Coalgebra FiniteModuleRep
open scoped TensorProduct Classical FiniteFunctions
attribute [local instance 2000] FiniteFunctions.functionCoalgebraStruct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance faithfulFusion : FusionCategory k (C) := semisimpleFusion k H
variable (X : FiniteModuleRep k H)
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "E" => image k (S)
local notation "Γ" => scalars k X
local notation "J" => groupLikeSubgroupMap k (E) (Γ)

theorem quotient_bijective_of_generator (h : IsTensorGenerator X) : Function.Bijective (Q) := by
  refine ⟨?_,quotient_surjective k (S)⟩
  intro a b eq
  obtain ⟨x,y,hy,z,e⟩ := (quotient_augmentation k X (a-b)).mp (by rw [map_sub,eq,sub_self])
  rw [(leftKernel.tensorGenerator_iff X).mp h] at hy
  obtain ⟨c,rfl⟩ := Algebra.mem_bot.mp hy
  rw [Bialgebra.counit_algebraMap] at z
  rw [z,map_zero,mul_zero] at e
  exact sub_eq_zero.mp e

variable [CharZero k] [Simple X]

/-- Natale, Example 4.2. The maximality assertion ranges over all central
bialgebra maps, with no commutativity assumption on the character ring. -/
theorem cyclic_hopf_center (h : IsTensorGenerator X) :
    ∃ (m : ℕ) (_ : NeZero m), m = Nat.card (fusionUniversalGradingGroup k (C)) ∧
      m ∣ simpleTensorOrder k X ∧
      ∃ f : (Multiplicative (ZMod m) → k) →ₐc[k] H, Function.Injective f ∧
        (∀ x a, Commute (f x) a) ∧
        ∀ {K : Type u} [Ring K] [Bialgebra k K] (j : K →ₐc[k] H),
          (∀ x a, Commute (j x) a) → j.toAlgHom.range ≤ f.toAlgHom.range := by
  let := fiber_nontrivial (Simple.not_isZero X)
  let := finite_groupLike k (E)
  obtain ⟨cyc,card,_⟩ := index k X
  let q := BialgEquiv.ofBijective (Q) (quotient_bijective_of_generator k X h)
  let m := Nat.card (Γ)
  let : NeZero m := ⟨Nat.card_pos.ne'⟩
  let d := FiniteFunctions.cyclicFourier k (A := Γ) (m := m) rfl
  let f := q.symm.toBialgHom.comp ((J).comp d.symm.toBialgHom)
  refine ⟨m,inferInstance,card.trans (h.index_eq_universalCard k),
    dvd_trans (dvd_of_eq card) (h.index_dvd_order k),f,q.symm.injective.comp
      ((groupLikeSubgroupMap_injective k (E) (Γ)).comp d.symm.injective),?_,?_⟩
  · intro x a
    apply q.injective
    change q (q.symm ((J) (d.symm x)) * a) = q (a * q.symm ((J) (d.symm x)))
    rw [map_mul,map_mul,q.apply_symm_apply]
    exact scalar_algebra_central k X _ _
  intro K _ _ j c
  rintro _ ⟨x,rfl⟩
  have central (y) (a : E) : Commute ((q.toBialgHom.comp j) y) a := by
    obtain ⟨b,rfl⟩ := q.surjective a
    exact (c y b).map q
  obtain ⟨y,hy⟩ := central_maximal k X (q.toBialgHom.comp j) central x
  refine ⟨d y,?_⟩
  change q.symm ((J) (d.symm (d y))) = j x
  rw [d.symm_apply_apply,hy]
  exact q.symm_apply_apply _

end CatLib.HopfImage
