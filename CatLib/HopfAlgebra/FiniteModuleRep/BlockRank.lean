/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:58:26 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.LinearTransformations
public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery
public import Mathlib.Algebra.Algebra.Subalgebra.Pi
public import Mathlib.Algebra.Central.End
public import Mathlib.Algebra.Central.Matrix

/-! # Counting simple modules by the center

The evaluation map on the simple modules is an algebra isomorphism. Its
center is the product of one copy of the ground field for each simple.
This lets us read the rank from any matrix presentation, without choosing
a permutation of its blocks (quantum-topology R221, 4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k H : Type*) [Field k] [Ring H] [Algebra k H]

/-- A product of nonzero central algebras has one central dimension per factor. -/
theorem finrank_center_of_pi {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)]
    [∀ i, Algebra.IsCentral k (A i)] (e : H ≃ₐ[k] ∀ i, A i) :
    Module.finrank k (Subalgebra.center k H) = Fintype.card I := by
  let f : (I → k) →ₗ[k] (∀ i, A i) := LinearMap.pi fun i =>
    (Algebra.linearMap k (A i)).comp (LinearMap.proj i)
  have mem (y : ∀ i, A i) : y ∈ Subalgebra.center k (∀ i, A i) ↔
      ∀ i, ∃ x : k, algebraMap k (A i) x = y i := by
    simp only [Subalgebra.center_pi, Subalgebra.mem_pi, Set.mem_univ, forall_const,
      Algebra.IsCentral.center_eq_bot, Algebra.mem_bot, Set.mem_range]
  let g := f.codRestrict (Subalgebra.center k (∀ i, A i)).toSubmodule
    (fun x => (mem _).mpr fun i => ⟨x i,rfl⟩)
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      exact funext fun i => (algebraMap k (A i)).injective (congrFun (congrArg Subtype.val h) i)
    · rintro ⟨y,hy⟩
      choose x hx using (mem y).mp hy
      exact ⟨x,Subtype.ext (funext hx)⟩
  rw [(e.subalgebraMap (Subalgebra.center k H)).toLinearEquiv.finrank_eq,
    Subalgebra.map_center_eq]
  exact (LinearEquiv.ofBijective g bij).finrank_eq.symm.trans (Module.finrank_pi k)

local notation "C" => FiniteModuleRep k H
local notation "F" => forget k H
local notation "I" => SimpleClass (FiniteModuleRep k H)

/-- Every simple representation has positive vector-space dimension. -/
theorem simple_finrank_pos (i : I) : 0 < Module.finrank k i.rep.V := by
  apply Nat.pos_of_ne_zero
  intro hz
  have : Subsingleton i.rep.V := Module.finrank_zero_iff.mp hz
  have e : 𝟙 i.rep = (0 : i.rep ⟶ i.rep) := by
    apply hom_ext
    ext x
    exact Subsingleton.elim _ _
  exact (id_nonzero i.rep) e

variable [FiniteDimensional k H] [IsAlgClosed k]
    (ss : ∀ X : FiniteModuleRep k H, IsFiniteSemisimple X)

/-- Wedderburn coordinates given by the action, including multiplicativity. -/
def simpleBlockEquiv : H ≃ₐ[k] (∀ i : I, Module.End k i.rep.V) :=
  letI := finiteAbelianOfLarge k H
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed C k) ss (F) (F)
  let f : H ≃ₗ[k] (∀ i : I, Module.End k i.rep.V) := (endAlgEquivOfLarge k H).toLinearEquiv.trans <|
    (End.linearEquiv (X := F) (R := k)).trans <|
      e.trans (LinearEquiv.piCongrRight fun _ => ModuleCat.homLinearEquiv)
  have ev (a : H) (i : I) (x : i.rep.V) : f a i x = i.rep.ρ a x :=
    endAlgEquivOfLarge_apply k H a i.rep x
  AlgEquiv.ofLinearEquiv f (by
    funext i
    apply LinearMap.ext
    intro x
    rw [ev, map_one]
    rfl) (by
    intro a b
    funext i
    apply LinearMap.ext
    intro x
    change f (a * b) i x = f a i (f b i x)
    rw [ev,ev,ev,map_mul]
    rfl)

theorem simpleBlockEquiv_apply (a : H) (i : I) (x : i.rep.V) :
    simpleBlockEquiv k H ss a i x = i.rep.ρ a x :=
  endAlgEquivOfLarge_apply k H a i.rep x

include ss

theorem finrank_eq_sum_simple_sq_of_semisimple [Fintype I] :
    Module.finrank k H = ∑ i : I, (Module.finrank k i.rep.V)^2 := by
  rw [(simpleBlockEquiv k H ss).toLinearEquiv.finrank_eq,Module.finrank_pi_fintype]
  simp [Module.finrank_linearMap,pow_two]

/-- Semisimple rank equals the dimension of the center. -/
theorem card_simpleClass_eq_finrank_center :
    Nat.card I = Module.finrank k (Subalgebra.center k H) := by
  let := finiteAbelianOfLarge k H
  let : Finite I := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite I
  let (i : I) : Nontrivial i.rep.V := Module.finrank_pos_iff.mp (simple_finrank_pos k H i)
  rw [Nat.card_eq_fintype_card]
  exact (finrank_center_of_pi k H (simpleBlockEquiv k H ss)).symm

theorem card_simpleClass_of_blocks {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    (e : H ≃ₐ[k] ∀ i, Matrix (Fin (d i)) (Fin (d i)) k) : Nat.card I = n := by
  let (i : Fin n) : NeZero (d i) := ⟨(hd i).ne'⟩
  rw [card_simpleClass_eq_finrank_center k H ss, finrank_center_of_pi k H e, Fintype.card_fin]

end CatLib.FiniteModuleRep
