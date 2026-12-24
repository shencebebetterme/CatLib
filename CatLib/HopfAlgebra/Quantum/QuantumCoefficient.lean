/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:04:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LowestRealization
public import CatLib.HopfAlgebra.Quantum.WordCoefficient

/-! # Evaluation of the universal word matrix on the finite quantum group -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.WordCoefficient
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {ι k V : Type*} [DecidableEq ι] [Field k] [AddCommGroup V] [Module k V]
    {D : Datum k ι} (ρ : U D →ₐ[k] End k V) (v : V) (a : ι → ℤ)
    (lo : ∀ i, ρ (F D i) v = 0) (wt : ∀ i, ρ (K D i) v = weight (D.param i) (a i) • v)

include lo wt in
theorem quantum_rules :
    Rules D.A a (fun i => weight (D.param i)) (fun i => quantumInteger k (D.param i))
      (fun g => ρ (gen D g)) v := by
  let x := path (fun g => ρ (gen D g)) v
  have tor (i : ι) (u : List ι) : ρ (K D i) (x u) =
      weight (D.param i) (level D.A a i u) • x u := by
    induction u with
    | nil => exact wt i
    | cons j u ih =>
      change ρ (K D i) (ρ (E D j) (x u)) =
        weight (D.param i) (level D.A a i (j::u)) • ρ (E D j) (x u)
      rw [← End.mul_apply,← map_mul,K_mul_E,map_smul,map_mul,LinearMap.smul_apply,
        End.mul_apply,ih,map_smul,smul_smul,level,weight_add,Datum.w]
  have inv (i : ι) (u : List ι) : ρ (Kinv D i) (x u) =
      weight (D.param i) (-(level D.A a i u)) • x u := by
    have e := congrArg (ρ (Kinv D i)) (tor i u)
    rw [← End.mul_apply,← map_mul,Kinv_mul_K,map_one,End.one_apply,map_smul] at e
    conv_rhs =>
      rhs; rw [e]
    rw [smul_smul,← weight_add,neg_add_cancel,weight_zero,one_smul]
  refine ⟨lo,?_,tor,inv⟩
  intro i j u
  change ρ (F D i) (ρ (E D j) (x u)) = ρ (E D j) (ρ (F D i) (x u)) - _
  rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul]
  split
  · next h =>
      subst j
      have e : F D i * E D i = E D i * F D i - D.coeff i • (K D i-Kinv D i) := by
        rw [← commutator,sub_sub_cancel]
      rw [e,map_sub,map_smul,map_sub,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.sub_apply,tor,inv,← sub_smul,smul_smul,Datum.coeff,quantumInteger,
        ← weight_eq,← weight_eq,div_eq_inv_mul]
  · next h => rw [sub_zero,E_mul_F D (Ne.symm h)]

end CatLib.QuantumGroup.WordCoefficient

namespace CatLib.QuantumGroup.Borel.Canonical
open WordCoefficient Lusztig Module HopfAlgebra Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}
    {D : Datum k ι} (π : U D →ₐc[k] H)


variable [DecidableEq ι] (a : ι → ℤ)

def wordSpace (D : Datum k ι) (a : ι → ℤ) :=
  Submodule.span k (Set.range fun u t : List (Generator ι) => eval D.q (entry D.A a D.d (t++u)))

namespace LowestForm
variable {π} (f : LowestForm π (fun i => (D.param i) ^ a i))

theorem word_value (w : List (Generator ι)) : f.c (word π w) = eval D.q (entry D.A a D.d w) := by
  let r := f.ρ.comp π.toAlgHom
  have eq : Rules D.A a (fun i => QuantumGroup.weight (D.param i))
      (fun i => quantumInteger k (D.param i)) (fun g => r (gen D g)) f.v :=
    quantum_rules r f.v a f.low f.eigen
  have act : applyWord (fun g => r (gen D g)) f.v w = f.ρ (word π w) f.v := by
    induction w with
    | nil => simp [applyWord,word]
    | cons i l ih =>
      rw [applyWord,ih,show word π (i::l) = π (gen D i) * word π l by simp [word],
        map_mul,End.mul_apply]
      rfl
  have q := eq.coefficient f.ev f.normalized f.top w
  rw [act,show f.ev (f.ρ (word π w) f.v) = _ from CyclicCoefficient.realize f.c _] at q
  exact q.trans (specialize a D w).symm

theorem word_dimension (surj : Function.Surjective π) :
    finrank k f.V = finrank k (wordSpace D a) := by
  have g : f.gram = fun u t : List (Generator ι) => eval D.q (entry D.A a D.d (t++u)) := by
    funext u t
    rw [← f.word_value a]
    simp [gram,word]
  rw [f.dimension surj,g]
  rfl

end LowestForm

variable [IsAlgClosed k] [FiniteDimensional k H] [Fintype ι]
    (pair : Paired π) {l : ℕ} (hq : IsPrimitiveRoot D.q l)
    (hd : ∀ i, (D.d i).Coprime l) (det : l.Coprime D.A.det.natAbs) (odd : Odd l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    (large : (BialgHom.id k H).toAlgHom ≠ (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))

include pair hq hd det odd surj fin conn powK large



theorem elementary_of_word_dimension [CharZero k] (hl : l.Prime)
    (moves : ∃ i, ¬ (l:ℤ) ∣ a i) (small : finrank k (wordSpace D a) < l)
    {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J) :
    letI := TwistedBy.hopfAlgebra hJ
    IsMulCommutative (GroupLike k (TwistedBy J)) ∧ ∀ g : GroupLike k (TwistedBy J), g ^ l = 1 := by
  have prim (i : ι) : IsPrimitiveRoot (D.param i) l := hq.pow_of_coprime _ (hd i)
  obtain ⟨f⟩ := realize_weight π pair hq hd det odd surj fin conn powK large hl.one_lt
    (fun i => (D.param i) ^ a i) (by
      intro i
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,(prim i).pow_eq_one,one_zpow])
  have mv : ∃ i, D.param i ^ a i ≠ 1 := by
    obtain ⟨i,hi⟩ := moves
    exact ⟨i,fun e => hi (((prim i).zpow_eq_one_iff_dvd _).mp e)⟩
  have le : finrank k f.V < l := (f.word_dimension a surj).trans_lt small
  exact elementary (V:=↥f.V) π pair hq hd det odd surj fin conn powK hl f.ρ (f.nontrivial mv) le hJ

end CatLib.QuantumGroup.Borel.Canonical
