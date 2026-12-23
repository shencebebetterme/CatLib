/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:33:55 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.ClassMap
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.TraceRetraction

/-! # Recovering a normal left coideal subalgebra from its augmentation ideal -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open Coalgebra HopfAlgebra WithConv IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "ε₀" => counit (R := k) (A := H)

open HigherIndicator
local notation "J" => toConv (LinearMap.id : H →ₗ[k] H)
local notation "S" => toConv (antipode k (A := H))

def augmentationIdeal (K : Subalgebra k H) : Submodule k H :=
  Submodule.span k {z | ∃ a x : H, x ∈ K ∧ (ε₀) x = 0 ∧ z = a*x}

variable [FiniteDimensional k H]

/-- A Sweedler expansion with all second factors in the coideal. -/
def adapted (x : H) : Coalgebra.Repr k x (Fin (finrank k H)) where
  index := Finset.univ
  left := finBasis k H
  right i := leg ((finBasis k H).coord i) x
  eq := by
    let b := finBasis k H
    change ∑ i, b i ⊗ₜ[k] slice (b.coord i) (comul (R := k) x) = _
    generalize comul (R := k) x = t
    induction t with
    | tmul a d =>
      simp only [slice_tmul,← TensorProduct.smul_tmul,Module.Basis.coord_apply]
      rw [← TensorProduct.sum_tmul,b.sum_repr]
    | add a d ha hd =>
      simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,ha,hd]

theorem adapted_mem {K : Subalgebra k H} (c : Stable K.toSubmodule) {x : H} (hx : x ∈ K)
    (i : Fin (finrank k H)) : (adapted (k := k) x).right i ∈ K := c x hx _

omit [FiniteDimensional k H] in
theorem move (a x : H) (r : Coalgebra.Repr k a (H × H)) :
    ∑ i ∈ r.index, adjointAverage (ℛ k (r.left i)) x * r.right i = a * x := by
  let u := toConv (LinearMap.mulRight k x)
  have e (y : H) : (u * (S)).ofConv y = adjointAverage (ℛ k y) x := by
    rw [(ℛ k y).convMul_apply]
    simp [u,adjointAverage,mul_assoc]
  simp_rw [← e]
  change ∑ i ∈ r.index, (u * (S)).ofConv (r.left i) * (J).ofConv (r.right i) = _
  rw [← r.convMul_apply,mul_assoc,LinearMap.antipode_mul_id,mul_one]
  rfl

omit [FiniteDimensional k H] in
theorem adjoint_counit (a x : H) :
    (ε₀) (adjointAverage (ℛ k a) x) = (ε₀) a * (ε₀) x := by
  let r := ℛ k a
  have w := congrArg (ε₀) (sum_counit_smul r)
  simp only [map_sum,map_smul,smul_eq_mul] at w
  unfold adjointAverage
  simp only [map_sum,Bialgebra.counit_mul,counit_antipode]
  rw [← w,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {K : Subalgebra k H}
local notation "g" => fun p : H →ₗ[k] H => ofConv ((S) * toConv p)

theorem kill_right (c : Stable K.toSubmodule) (p : H →ₗ[k] H)
    (hp : ∀ a ∈ K, ∀ x : H, p (a*x) = a * p x)
    {x : H} (hx : x ∈ K) (z : (ε₀) x = 0) (a : H) : (g) p (x*a) = 0 := by
  let r := adapted (k := k) x
  let s := ℛ k a
  rw [(r.mul s).convMul_apply]
  simp only [Repr.mul_index,Repr.mul_left,Repr.mul_right,Finset.sum_product,
    antipode_mul_antidistrib]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have aux (i) : p (r.right i * s.right j) = r.right i * p (s.right j) :=
    hp _ (adapted_mem c hx i) _
  simp_rw [aux,mul_assoc,← mul_assoc (antipode k (r.left _))]
  rw [← Finset.mul_sum,← Finset.sum_mul,sum_antipode_mul_eq_smul,z,zero_smul,zero_mul,mul_zero]

theorem kill_augmentation (c : Normal K.toSubmodule) (p : H →ₗ[k] H)
    (hp : ∀ a ∈ K, ∀ x : H, p (a*x) = a * p x) :
    augmentationIdeal K ≤ LinearMap.ker ((g) p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,x,hx,z,rfl⟩
  change (g) p (a*x) = 0
  rw [← move a x (ℛ k a),map_sum]
  exact Finset.sum_eq_zero fun i _ => kill_right c.stable p hp
    (c.adjoint x hx _) (by rw [adjoint_counit,z,mul_zero]) _

variable {L : Subalgebra k H}

/-- The counit-normalized K-linear projection suffices for descent.
The source left coideal does not have to be normal. -/
theorem le_of_retraction (l : Stable L.toSubmodule) (c : Normal K.toSubmodule)
    (p : H →ₗ[k] H) (mem : ∀ x, p x ∈ K) (one : p 1 = 1)
    (hp : ∀ a ∈ K, ∀ x : H, p (a*x) = a * p x)
    (h : augmentationIdeal L ≤ augmentationIdeal K) : L ≤ K := by
  have norm : (g) p 1 = 1 := by
    change ((S) * toConv p).ofConv 1 = 1
    simp [LinearMap.convMul_apply,Algebra.TensorProduct.one_def,one]
  have acts (x : H) (hx : x ∈ L) : (g) p x = (ε₀) x • (1 : H) := by
    have ht : x - (ε₀) x • 1 ∈ augmentationIdeal L := by
      apply Submodule.subset_span
      refine ⟨1,_,L.sub_mem hx (L.toSubmodule.smul_mem (ε₀ x) L.one_mem),?_,(one_mul _).symm⟩
      rw [map_sub,map_smul,Bialgebra.counit_one,smul_eq_mul,mul_one,sub_self]
    have z : (g) p (x - (ε₀) x • 1) = 0 := kill_augmentation c p hp (h ht)
    rw [map_sub,map_smul,norm,sub_eq_zero] at z
    exact z
  intro x hx
  have e : p x = x := by
    let r := adapted (k := k) x
    have w : (J) * ((S) * toConv p) = toConv p := by
      rw [← mul_assoc,LinearMap.id_mul_antipode,one_mul]
    have t : (J) * 1 = (J) := mul_one _
    change (toConv p).ofConv x = (J).ofConv x
    conv_lhs => rw [← w,r.convMul_apply]
    conv_rhs => rw [← t,r.convMul_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun a => r.left i * a)
      ((acts _ (adapted_mem l hx i)).trans (by rw [LinearMap.convOne_apply,
        Algebra.algebraMap_eq_smul_one]))
  exact e ▸ mem x

/-- Burciu 5.2(2) in the semisimple Hopf setting of §5. Only the target
subalgebra K needs to be normal. -/
theorem augmentation_le_iff [CharZero k] [IsSemisimpleRing H]
    (l : Stable L.toSubmodule) (c : Normal K.toSubmodule) :
    augmentationIdeal L ≤ augmentationIdeal K ↔ L ≤ K := by
  obtain ⟨p,mem,one,hp⟩ := trace_retraction c.stable
  refine ⟨le_of_retraction l c p mem one hp,fun h => Submodule.span_mono ?_⟩
  rintro z ⟨a,x,hx,w,rfl⟩
  exact ⟨a,x,h hx,w,rfl⟩

end CatLib.LeftCoideal
