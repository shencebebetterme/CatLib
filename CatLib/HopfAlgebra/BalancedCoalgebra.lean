/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:10:42 +08:00
-/
module

public import CatLib.HopfAlgebra.BalancedProjections
public import Mathlib.RingTheory.Coalgebra.Quotient

/-! # The coalgebra of the balanced product of two split extensions -/

@[expose] public section
noncomputable section
namespace CatLib.TriangularDecomposition
open Coalgebra WithConv GroupLikeTensor
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k]

section
variable {V W : Type*} [AddCommGroup V] [Module k V] [Coalgebra k V]
    [AddCommGroup W] [Module k W] [Coalgebra k W]

theorem coideal_of_pair (a b : V →ₗc[k] W) (M : Submodule k W)
    (e : M = LinearMap.range (a.toLinearMap - b.toLinearMap)) : M.IsCoideal := by
  have h : M.mkQ ∘ₗ a.toLinearMap = M.mkQ ∘ₗ b.toLinearMap := by
    refine LinearMap.ext fun x => sub_eq_zero.mp ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_sub,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero,e]
    exact ⟨x,rfl⟩
  constructor
  · intro x hx
    rw [e] at hx
    obtain ⟨x,rfl⟩ := hx
    change counit (R := k) (a x - b x) = 0
    rw [map_sub,CoalgHomClass.counit_comp_apply,CoalgHomClass.counit_comp_apply,sub_self]
  · intro x hx
    rw [e] at hx
    obtain ⟨x,rfl⟩ := hx
    change TensorProduct.map _ _ (comul (a x - b x)) = 0
    rw [map_sub,map_sub,sub_eq_zero,← CoalgHomClass.map_comp_comul_apply,
      ← CoalgHomClass.map_comp_comul_apply,← LinearMap.comp_apply,← TensorProduct.map_comp]
    change TensorProduct.map (M.mkQ ∘ₗ a.toLinearMap) (M.mkQ ∘ₗ a.toLinearMap) (comul x) = _
    rw [h,TensorProduct.map_comp]; rfl

end
variable {T P N : Type*} [Ring T] [HopfAlgebra k T] [Ring P] [HopfAlgebra k P]
    [Ring N] [HopfAlgebra k N] (u : SplitTorus k T P) (v : SplitTorus k T N)

instance relations_coideal : (relations u v).IsCoideal := by
  let a := ((product (CoalgHom.id k P) u.s.toCoalgHom).rTensor N)
  let b := ((product v.s.toCoalgHom (CoalgHom.id k N)).lTensor P).comp
    (Coalgebra.TensorProduct.assoc k k P T N).toCoalgHom
  apply coideal_of_pair a b
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,t,y,rfl⟩
    exact ⟨(x ⊗ₜ[k] t) ⊗ₜ[k] y,rfl⟩
  · rintro _ ⟨w,rfl⟩
    induction w using TensorProduct.inductionOn with
    | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
    | tmul z y =>
      induction z using TensorProduct.inductionOn with
      | add _ _ i j => rw [TensorProduct.add_tmul,map_add]; exact Submodule.add_mem _ i j
      | tmul x t => exact Submodule.subset_span ⟨x,t,y,rfl⟩

abbrev Space := (P ⊗[k] N) ⧸ relations u v

def quotient : P ⊗[k] N →ₗc[k] Space u v :=
  Coalgebra.Quotient.mkQCoalgHom _

theorem balance (x : P) (t : T) (y : N) :
    quotient u v ((x * u.s t) ⊗ₜ[k] y) = quotient u v (x ⊗ₜ[k] (v.s t * y)) := by
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x,t,y,rfl⟩)

theorem quotient_surj : Function.Surjective (quotient u v) :=
  (relations u v).mkQ_surjective

theorem lift_product {L : Type*} [Ring L] [HopfAlgebra k L] (f : P →ₐc[k] L)
    (g : N →ₐc[k] L) (e : ∀ t, f (u.s t) = g (v.s t)) :
    ∃ p : Space u v →ₗc[k] L, p.comp (quotient u v) = product f.toCoalgHom g.toCoalgHom := by
  have ker : relations u v ≤ (product f.toCoalgHom g.toCoalgHom).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,t,y,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,sub_eq_zero]
    change f (x * u.s t) * g y = f x * g (v.s t * y)
    rw [map_mul,map_mul,e,mul_assoc]
  obtain ⟨p,hp⟩ := descend _ (quotient_surj u v) (product f.toCoalgHom g.toCoalgHom)
    (by change (relations u v).mkQ.ker ≤ _; rw [Submodule.ker_mkQ]; exact ker)
  exact ⟨p,CoalgHom.ext hp⟩

variable {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]

def mix (p : WithConv (C →ₗ[k] P)) (n : WithConv (C →ₗ[k] N)) (x : C) : Space u v :=
  quotient u v (TensorProduct.map p.ofConv n.ofConv (comul x))

theorem shift (p : WithConv (C →ₗ[k] P)) (r : WithConv (C →ₗ[k] T))
    (n : WithConv (C →ₗ[k] N)) (x : C) :
    mix u v (p * u.s.toAlgHom.convPostcomp r) n x =
      mix u v p (v.s.toAlgHom.convPostcomp r * n) x := by
  let F := LinearMap.mul' k P ∘ₗ TensorProduct.map p.ofConv
    (u.s.toAlgHom.convPostcomp r).ofConv
  let G := LinearMap.mul' k N ∘ₗ TensorProduct.map (v.s.toAlgHom.convPostcomp r).ofConv n.ofConv
  have e (z : (C ⊗[k] C) ⊗[k] C) :
      quotient u v (TensorProduct.map F n.ofConv z) =
      quotient u v (TensorProduct.map p.ofConv G (TensorProduct.assoc k C C C z)) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ i j => simp only [map_add,i,j]
    | tmul t c =>
      induction t using TensorProduct.inductionOn with
      | add _ _ i j => simp only [TensorProduct.add_tmul,map_add,i,j]
      | tmul a b => exact balance u v (p.ofConv a) (r.ofConv b) (n.ofConv c)
  have h := e ((comul (R := k)).rTensor C (comul x))
  rw [coassoc_apply] at h
  change quotient u v (TensorProduct.map (F ∘ₗ comul) n.ofConv (comul x)) =
    quotient u v (TensorProduct.map p.ofConv (G ∘ₗ comul) (comul x))
  rw [← LinearMap.comp_id n.ofConv,← LinearMap.comp_id p.ofConv,
    TensorProduct.map_comp,TensorProduct.map_comp]
  exact h

theorem mix_right (p : WithConv (C →ₗ[k] P)) (x : C) :
    mix u v p 1 x = quotient u v (p.ofConv x ⊗ₜ[k] 1) := by
  change quotient u v (TensorProduct.map p.ofConv
    ((Algebra.linearMap k N) ∘ₗ counit) (comul x)) = _
  rw [← LinearMap.comp_id p.ofConv,TensorProduct.map_comp,LinearMap.comp_apply,
    ← LinearMap.lTensor_def,lTensor_counit_comul,TensorProduct.map_tmul]
  simp

theorem mix_left (n : WithConv (C →ₗ[k] N)) (x : C) :
    mix u v 1 n x = quotient u v (1 ⊗ₜ[k] n.ofConv x) := by
  change quotient u v (TensorProduct.map ((Algebra.linearMap k P) ∘ₗ counit)
    n.ofConv (comul x)) = _
  rw [← LinearMap.comp_id n.ofConv,TensorProduct.map_comp,LinearMap.comp_apply,
    ← LinearMap.rTensor_def,rTensor_counit_comul,TensorProduct.map_tmul]
  simp

theorem mix_precomp {D : Type*} [AddCommGroup D] [Module k D] [Coalgebra k D]
    (p : WithConv (C →ₗ[k] P)) (n : WithConv (C →ₗ[k] N)) (f : D →ₗc[k] C) (x : D) :
    mix u v p n (f x) = mix u v (f.convPrecomp p) (f.convPrecomp n) x := by
  unfold mix
  rw [← CoalgHomClass.map_comp_comul_apply,← LinearMap.comp_apply,← TensorProduct.map_comp]
  rfl

def reduce (v : SplitTorus k T N) (n : C →ₗc[k] N) : WithConv (C →ₗ[k] N) :=
  anti ((v.s.comp v.r).toCoalgHom.comp n) * cv n

theorem restore (n : C →ₗc[k] N) :
    v.s.toAlgHom.convPostcomp (cv (v.r.toCoalgHom.comp n)) * reduce v n = cv n := by
  change cv ((v.s.comp v.r).toCoalgHom.comp n) * (anti _ * cv n) = _
  rw [← mul_assoc,anti_right,one_mul]

theorem recover (p : Space u v →ₗc[k] P) (n : Space u v →ₗc[k] N)
    (hp : p.comp (quotient u v) = product (CoalgHom.id k P) (u.s.comp v.r).toCoalgHom)
    (hn : n.comp (quotient u v) = product (v.s.comp u.r).toCoalgHom (CoalgHom.id k N))
    (z : Space u v) : mix u v (cv p) (reduce v n) z = z := by
  obtain ⟨x,rfl⟩ := quotient_surj u v z
  rw [mix_precomp]
  let a := (v.s.comp u.r).toCoalgHom.comp (first (B := N))
  let b := v.r.toCoalgHom.comp (second (A := P))
  have e : (quotient u v).convPrecomp (cv p) =
      cv first * u.s.toAlgHom.convPostcomp (cv b) := by
    change cv (p.comp (quotient u v)) = _
    rw [hp,cv_product]; rfl
  have d : (quotient u v).convPrecomp (cv n) = cv a * cv second := by
    change cv (n.comp (quotient u v)) = _
    rw [hn,cv_product]; rfl
  have c : (quotient u v).convPrecomp (cv (v.r.toCoalgHom.comp n)) =
      cv (u.r.toCoalgHom.comp first) * cv b := by
    have h : v.r.toCoalgHom.comp (n.comp (quotient u v)) =
        product u.r.toCoalgHom v.r.toCoalgHom := by
      rw [hn]
      apply CoalgHom.ext
      intro y
      induction y using TensorProduct.inductionOn with
      | add _ _ i j => rw [map_add,map_add,i,j]
      | tmul x y =>
        change v.r (v.s (u.r x) * y) = u.r x * v.r y
        rw [map_mul,v.retract]
    change cv (v.r.toCoalgHom.comp (n.comp (quotient u v))) = _
    rw [h,cv_product]
  have t := congrArg (quotient u v).convPrecomp (restore v n)
  rw [map_mul,d] at t
  change v.s.toAlgHom.convPostcomp ((quotient u v).convPrecomp
    (cv (v.r.toCoalgHom.comp n))) * _ = _ at t
  rw [c,map_mul,mul_assoc] at t
  have cancel := congrArg (fun f => anti a * f) t
  change anti a * (cv a * _) = anti a * (cv a * _) at cancel
  rw [← mul_assoc,anti_left,one_mul,← mul_assoc,anti_left,one_mul] at cancel
  rw [e,shift,cancel]
  unfold mix cv
  rw [ofConv_toConv,ofConv_toConv,project_comul]

end CatLib.TriangularDecomposition
