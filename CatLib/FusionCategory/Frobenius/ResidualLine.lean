/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:45:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AlgebraicPlaces

/-! # Identification of the special line with prescribed coordinate -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {l L : Type} [Field l] [Field L] [Algebra l L] {z : L}

structure Fiber (V : ValuationSubring k) (W : ValuationSubring N) (x : N)
    (l : Type) [Field l] [Algebra l L] (z : L) where
  gauss : Gauss V W (pt x)
  e : ResidueField V ≃+* l
  r : ResidueField W ≃+* L
  base : ∀ a, r (gauss.above.embed a) = algebraMap l L (e a)
  coord : r (atResidue gauss.vars ()) = z

theorem fiber [Algebra.IsAlgebraic (Base k x) N] [IsAlgClosed N]
    [Algebra.IsAlgebraic (Base l z) L] [IsAlgClosed L] (g : Gauss V W (pt x))
    (e : ResidueField V ≃+* l) (tr : Transcendental l z) :
    Nonempty (Fiber V W x l z) := by
  let _ := g.above.embed.toAlgebra
  have := gauss_algebraic g
  have : IsAlgClosed (ResidueField W) := ValuedDescent.closed_residue W
  let f := (aeval (pt z) : MvPolynomial Unit l →ₐ[l] L).toRingHom.comp (MvPolynomial.map e.toRingHom)
  have i : Injective f := (show Injective (aeval (R := l) (pt z)) from ind tr).comp
    (MvPolynomial.map_injective e.toRingHom e.injective)
  obtain ⟨q,m⟩ := embed_generators ((g.above.gauss_iff g.vars).mp g) f i
  have c (d) : q (g.above.embed d) = algebraMap l L (e d) := by
    have v := m (C d)
    rw [aeval_C] at v
    exact v.trans (by simp [f])
  have v (j) : q (atResidue g.vars j) = pt z j := by
    have a := m (X j)
    rw [aeval_X] at a
    exact a.trans (by simp [f])
  have a (d : l) : q ((g.above.embed.comp e.symm.toRingHom) d) = algebraMap l L d :=
    (c _).trans (congrArg (algebraMap l L) (e.apply_symm_apply d))
  let _ := q.toAlgebra
  have := algebraic_embedding (y := pt z) q _ a (fun j => ⟨_,v j⟩)
  have t : Bijective q :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ResidueField W) (K := L)
  exact ⟨g,e,RingEquiv.ofBijective q t,c,v ()⟩

namespace Fiber
variable (b : Fiber V W x l z)

def red : W →+* L := b.r.toRingHom.comp (residue W)

theorem on_const (c : V) :
    b.red (b.gauss.above.i c) = algebraMap l L (b.e (residue V c)) := by
  rw [red,RingHom.comp_apply,← b.gauss.above.embed_spec]
  exact b.base _

theorem on_x : b.red ⟨x,b.gauss.vars ()⟩ = z := b.coord

theorem is_placed : placed b.red := residue_placed b.r.toRingHom

theorem surj : Surjective b.red := b.r.surjective.comp residue_surjective

theorem descends (g : decomposition k x W) :
    ∃ h : Γ l z, Matches b.r.toRingHom g.val.toRingEquiv h.toRingEquiv := by
  let ρ := (action (Base k x)).comp (decomposition k x W).subtype
  have st : Stable ρ W.toSubring := fun a v m => (a.2 v).mpr m
  let d : W ≃+* W := st.action g
  let F : RingAut L := (b.r.symm.trans (ResidueField.mapEquiv d)).trans b.r
  have eq (a : W) : F (b.red a) = b.red (d a) := by
    change b.r (ResidueField.mapEquiv d (b.r.symm (b.r (residue W a)))) = _
    rw [b.r.symm_apply_apply]
    exact congrArg b.r (ResidueField.map_residue (d : W →+* W) _)
  have c (a : l) : F (algebraMap l L a) = algebraMap l L a := by
    obtain ⟨a,rfl⟩ := b.e.surjective a
    obtain ⟨a,rfl⟩ := residue_surjective a
    rw [← b.on_const,eq]
    exact congrArg b.red (Subtype.ext (fixes_scalar g.val a.val))
  have v : F z = z := by
    rw [← b.on_x,eq]
    exact congrArg b.red (Subtype.ext (fixes_x g.val))
  let h : Γ l z := AlgEquiv.ofRingEquiv (f := F)
    (fun u => fixed_vars c (z := pt z) (fun _ => v) u.2)
  exact ⟨h,fun u w t => (congrArg b.red (show w = d u from Subtype.ext t.symm)).trans (eq u).symm⟩

variable [IsGalois (Base k x) N] [Infinite (ResidueField V)]

theorem lift (h : Γ l z) : ∃ g : decomposition k x W,
    Matches b.r.toRingHom g.val.toRingEquiv h.toRingEquiv := by
  let ρ := action (Base k x)
  obtain ⟨S,i,w⟩ := b.gauss.constants (ρ := ρ) fun c g => fixes_scalar g c
  have d : localOrbit ρ := fun y => Affine.generic_locally_constant y
  let f := h.toRingHom.comp b.red
  have mf : placed f := residue_placed (h.toRingHom.comp b.r.toRingHom)
  have c (a) : f (b.gauss.above.i a) = b.red (b.gauss.above.i a) := by
    change h (b.red _) = b.red _
    rw [b.on_const,fixes_scalar]
  have v (j) : f ⟨_,b.gauss.vars j⟩ = b.red ⟨_,b.gauss.vars j⟩ := by
    change h (b.red ⟨x,b.gauss.vars ()⟩) = b.red ⟨x,b.gauss.vars ()⟩
    rw [b.on_x,fixes_x]
  obtain ⟨g,t,m⟩ := conjugate_places (ρ := ρ) w w i d mf b.is_placed (by
    intro a y e u
    rw [show y = a from Subtype.ext e.symm]
    apply b.gauss.agree c v (fun r => (b.is_placed r).mpr)
    let E : IntermediateField (Base k x) N := ⊥
    have p : a.val ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E,IntermediateField.mem_fixedField_iff]
      exact fun j _ => u j
    obtain ⟨s,eq⟩ := IntermediateField.mem_bot.mp p
    exact eq ▸ s.2)
  exact ⟨⟨g,t⟩,m⟩

end Fiber

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
