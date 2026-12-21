/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:23:38 +08:00
-/
module

public import CatLib.RepresentationTheory.ExtensionTrace.Lift

/-! # Trace on one simple block -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionTrace
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
    (ρ : A →ₐ[k] End k V)

namespace Block
variable {ρ} (s : Block ρ)
include s in
theorem trace_mem (x : classes ρ) : trace ρ x ∈ second k A := by
  refine ⟨cyclic ρ x,fun a ha => ?_⟩
  exact Submodule.smul_induction_on (I := Ring.jacobson A) (N := Ring.jacobson A)
    (p := fun z => trace ρ x z = 0) ha
    (fun c hc d hd => square_zero ρ x (s.kill _ hc) (s.kill _ hd))
    (fun m n hm hn => by rw [map_add,hm,hn,add_zero])

variable [FiniteDimensional k V] [Nontrivial V]

include s in
/-- The trace against radical elements supported at this block
detects the class, including in positive characteristic. -/
theorem zero_of_trace (c : classes ρ)
    (z : ∀ x ∈ Ring.jacobson A, ∀ t : End k V, trace ρ c (x * s.lift t) = 0) : c = 0 := by
  obtain ⟨u,nu⟩ := exists_ne (0 : V)
  obtain ⟨l,hu⟩ := Module.Projective.exists_dual_eq_one k nu
  obtain ⟨d,rfl⟩ := onto ρ c
  apply s.inner_of_zero u l hu
  intro x hx
  apply LinearMap.ext
  intro v
  by_contra ne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k (show d.val x v ≠ 0 from ne)
  have h := z x hx (f.smulRight v)
  rw [trace_apply,leibniz,s.section_eq,s.kill _ hx,zero_mul,add_zero,
    show d.val x * f.smulRight v = f.smulRight (d.val x v) by ext; simp,
    LinearMap.trace_smulRight,hf] at h
  exact one_ne_zero h

include s in
theorem trace_injective : Function.Injective (trace ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c h
  exact s.zero_of_trace c fun _ _ _ => by rw [h]; rfl

omit [Nontrivial V] in
theorem trace_derive (u : V) (l : Dual k V) (hu : l u = 1) (φ : second k A)
    (x : A) (hx : x ∈ Ring.jacobson A) :
    trace ρ (ExtensionTrace.mk ρ (s.derive u l φ)) x = φ.val (x * s.lift 1) := by
  let b := Module.finBasis k V
  let d := (s.derive u l φ).val x
  have e : (∑ i, (b.coord i).smulRight (b i)) = (1 : End k V) := by
    ext v
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Basis.coord_apply,b.sum_repr,End.one_apply]
  change LinearMap.trace k V d = _
  rw [← mul_one d,← e,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show d * (b.coord i).smulRight (b i) = (b.coord i).smulRight (d (b i)) by ext; simp,
    LinearMap.trace_smulRight]
  exact s.derive_entry u l φ hu x hx _ _

end Block
end CatLib.ExtensionTrace
