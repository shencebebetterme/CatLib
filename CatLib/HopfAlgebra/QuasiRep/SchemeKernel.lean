/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:23:04 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Freeness
public import CatLib.HopfAlgebra.QuasiRep.Hopf

/-! # The fiber over the identity of a finite group scheme quotient -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open TensorProduct QuasiBialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
universe u
variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (f : A →ₐc[k] B) (q : C →ₐc[k] A)

/-- The scheme-theoretic kernel is cut out by the pullback of the
augmentation ideal. -/
def KernelFiber : Prop :=
  RingHom.ker f = Ideal.span (q '' (RingHom.ker (Bialgebra.counitAlgHom k C) : Set C))

theorem KernelFiber.composite (h : KernelFiber f q) (z : C) :
    f (q z) = algebraMap k B (Coalgebra.counit (R:=k) z) := by
  let ε := Bialgebra.counitAlgHom k C
  have hm : f (q (z - algebraMap k C (ε z))) = 0 := by
    apply RingHom.mem_ker.mp
    rw [show RingHom.ker f = _ from h]
    exact Ideal.subset_span ⟨_,RingHom.mem_ker.mpr (by rw [map_sub,ε.commutes];exact sub_self (ε z)),rfl⟩
  rw [map_sub,map_sub,sub_eq_zero] at hm
  change f (q z) = f.toAlgHom (q.toAlgHom (algebraMap k C (ε z))) at hm
  rw [q.toAlgHom.commutes,f.toAlgHom.commutes] at hm
  exact hm

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] [IsAlgClosed k]

/-- Freeness over the quotient supplies coordinates. Evaluation at its
identity descends to the kernel, so the fiber has at least the free rank. -/
theorem KernelFiber.dimension (h : KernelFiber f q) (hq : Function.Injective q) :
    Module.finrank k A ≤ Module.finrank k B * Module.finrank k C := by
  let i : (ofBialgebra k C).Embedding (ofBialgebra k A) :=
    { toAlgHom := q.toAlgHom
      counit := CoalgHomClass.counit_comp_apply q
      delta := CoalgHomClass.map_comp_comul_apply q
      associator := map_one _
      injective := hq }
  let := Module.compHom A i.toAlgHom.toRingHom
  obtain ⟨n,_,d,⟨E⟩⟩ := i.exists_free_basis (ofBialgebra_isQuasiHopf k C)
    (ofBialgebra_isQuasiHopf k A)
  let ε := Bialgebra.counitAlgHom k C
  have em (z : C) (a : A) (j : Fin n) : E (q z * a) j = z * E a j :=
    congrFun (E.map_smul z a) j
  let L : A →ₗ[k] (Fin n → k) :=
    { toFun a j := ε (E a j)
      map_add' := by intros; ext; simp
      map_smul' := by
        intro r a
        ext j
        rw [Algebra.smul_def,← q.toAlgHom.commutes]
        change ε (E (q (algebraMap k C r) * a) j) = r * ε (E a j)
        rw [em,map_mul,ε.commutes]
        simp }
  have surj : Function.Surjective L := by
    intro y
    refine ⟨E.symm (fun j => algebraMap k C (y j)),?_⟩
    ext j
    simp [L,ε]
  have ker : LinearMap.ker f.toAlgHom.toLinearMap ≤ LinearMap.ker L := by
    intro x hx
    have hx' : x ∈ Submodule.span A (q '' (RingHom.ker ε : Set C)) :=
      (show RingHom.ker f ≤ _ from le_of_eq h) (show x ∈ RingHom.ker f from hx)
    suffices ∀ a : A, L (x * a) = 0 from by simpa using this 1
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,hz,rfl⟩ := hx
      intro a
      ext j
      change ε (E (q z * a) j) = 0
      rw [em,map_mul,RingHom.mem_ker.mp hz,zero_mul]
    | zero => simp
    | add x y _ _ p r => simp [add_mul,p,r]
    | smul u x _ p =>
      intro a
      rw [smul_eq_mul,mul_comm u,mul_assoc]
      exact p _
  have e := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi,Fintype.card_fin] at e
  have en : n ≤ Module.finrank k B := by
    have e₁ := f.toAlgHom.toLinearMap.finrank_range_add_finrank_ker
    have e₂ := Submodule.finrank_le (LinearMap.range f.toAlgHom.toLinearMap)
    have := Submodule.finrank_mono ker
    omega
  rw [d,mul_comm]
  exact Nat.mul_le_mul_right _ en

end CatLib.CoordinateCocycle
