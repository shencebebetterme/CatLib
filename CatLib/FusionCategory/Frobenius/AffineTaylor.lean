/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:59:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JetExtension
public import CatLib.FusionCategory.Frobenius.FractionSamples

/-! # Expansions from the generic point towards a constant point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

namespace Infinitesimal

open Polynomial Affine.Jets
variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E] {q : ℕ}

variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {dir : J → k} {h : 0 < q} {τ : N →+* Truncated N q}
open IntermediateField

def line (j : A →+* B) (z : J → B) (c : J → A) :
    MvPolynomial J A →+* B[X] :=
  MvPolynomial.eval₂Hom (C.comp j) fun i => C (z i) + X * (C (j (c i)) - C (z i))

theorem line_zero (j : A →+* B) (z : J → B) (c : J → A) (a : MvPolynomial J A) :
    (line j z c a).eval 0 = MvPolynomial.eval₂Hom j z a := by
  induction a using MvPolynomial.induction_on with
  | C b => simp [line]
  | add a b e t => rw [map_add,eval_add,e,t,map_add]
  | mul_X a i e => rw [map_mul,eval_mul,e,map_mul]; simp [line]

theorem poly_mem (k : Type) [Field k] [Algebra k N] (z : J → N) (a : MvPolynomial J k) :
    MvPolynomial.aeval z a ∈ adjoin k (range z) := by
  let E := adjoin k (range z)
  induction a using MvPolynomial.induction_on with
  | C b => rw [MvPolynomial.aeval_C]; exact E.algebraMap_mem b
  | add a b e t => rw [map_add]; exact E.add_mem e t
  | mul_X a i e =>
    rw [map_mul,MvPolynomial.aeval_X]
    exact E.mul_mem e (subset_adjoin _ _ (mem_range_self i))

theorem inclusion {F : IntermediateField k N} (eq : F = adjoin k (range z))
    (ind : AlgebraicIndependent k z) :
    ∃ j : MvPolynomial J k →+* F, Injective j ∧ Fractions j ∧
      ∀ a, (j a).val = MvPolynomial.aeval z a := by
  subst F
  let E := adjoin k (range z)
  have mem := poly_mem k z
  let j := (MvPolynomial.aeval z : MvPolynomial J k →ₐ[k] N).toRingHom.codRestrict E.toSubring mem
  refine ⟨j,fun _ _ h => ind (congrArg Subtype.val h),?_,fun _ => rfl⟩
  intro x
  obtain ⟨a,b,t⟩ := (mem_adjoin_range_iff _ _ _).mp x.2
  by_cases e : MvPolynomial.aeval z b = (0:N)
  · have z : x = 0 := Subtype.ext (by rw [t,e,div_zero]; rfl)
    exact ⟨0,1,by rw [map_one]; exact one_ne_zero,by rw [z,zero_mul,map_zero]⟩
  exact ⟨a,b,fun v => e (congrArg Subtype.val v),Subtype.ext ((eq_div_iff e).mp t)⟩

structure Taylor (z : J → N) (dir : J → k) (h : 0 < q) (τ : N →+* Truncated N q) : Prop where
  base : ∀ a, τ (MvPolynomial.aeval z a) = cut q (line (algebraMap k N) z dir a)
  red : ∀ a, reduce h (τ a) = a

theorem taylor (ind : AlgebraicIndependent k z)
    [Algebra.IsSeparable (adjoin k (range z)) N] (dir : J → k) (h : 0 < q) :
    ∃ τ, Taylor z dir h τ := by
  let F := adjoin k (range z)
  obtain ⟨j,inj,fr,d⟩ := inclusion (F := F) rfl ind
  let u := (cut q).comp (line (algebraMap k N) z dir)
  have r (a) : reduce h (u a) = (j a).val := by
    rw [d,RingHom.comp_apply,reduce_cut,line_zero]; rfl
  obtain ⟨v,t⟩ := fr.extend (ψ := u) inj (fun a n => unit_of_reduce h (by
    rw [r,d];exact (map_ne_zero_iff _ ind).mpr n))
  have base : ∀ a : F, reduce h (v a) = algebraMap F N a := by
    intro a
    obtain ⟨b,c,n,e⟩ := fr a
    apply mul_right_cancel₀ (show algebraMap F N (j c) ≠ 0 from
      (map_ne_zero_iff _ (algebraMap F N).injective).mpr n)
    rw [← map_mul,e]
    change _ * (j c).val = (j b).val
    rw [← r,← r,← t,← t,← map_mul,← map_mul,e]
  have := Algebra.FormallyEtale.of_isSeparable F N
  obtain ⟨τ,f,l⟩ := smooth h v base
  exact ⟨τ,fun a => by rw [← d]; exact (f (j a)).trans (t a),l⟩

namespace Taylor

variable (w : Taylor z dir h τ)
include w

theorem constants (c : k) : τ (algebraMap k N c) = ct q (algebraMap k N c) := by
  simpa only [MvPolynomial.aeval_C,line,MvPolynomial.eval₂Hom_C,RingHom.comp_apply] using!
    w.base (MvPolynomial.C c)

theorem vars (i) : τ (z i) =
    ct q (z i) + cut q X * (ct q (algebraMap k N (dir i)) - ct q (z i)) := by
  simpa only [MvPolynomial.aeval_X,line,MvPolynomial.eval₂Hom_X',map_add,map_mul,map_sub] using!
    w.base (MvPolynomial.X i)

theorem equivariant [Algebra.IsSeparable (adjoin k (range z)) N]
    (ind : AlgebraicIndependent k z) (g : RingAut N)
    (fixed : ∀ a ∈ adjoin k (range z), g a = a) (x : N) :
    changeRing q g.toRingHom (τ x) = τ (g x) := by
  let F := adjoin k (range z)
  have := Algebra.FormallyEtale.of_isSeparable F N
  let l := (changeRing q g.toRingHom).comp τ
  let r := τ.comp g.toRingHom
  suffices l = r from RingHom.congr_fun this x
  apply unique (A := F) h
  · obtain ⟨j,_,fr,t⟩ := inclusion (F := F) rfl ind
    have eq (a : MvPolynomial J k) : l (j a).val = r (j a).val := by
      rw [RingHom.comp_apply,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom,fixed _ (j a).2,t,w.base,change_cut]
      apply congrArg (cut q)
      have c (x : k) : g (algebraMap k N x) = algebraMap k N x := fixed _ (F.algebraMap_mem _)
      have v (i) : g (z i) = z i := fixed _ (subset_adjoin _ _ (mem_range_self i))
      induction a using MvPolynomial.induction_on with
      | C a => simp [line,c]
      | add a b e t => rw [map_add,Polynomial.map_add,e,t]
      | mul_X a i e => rw [map_mul,Polynomial.map_mul,e];simp [line,c,v]
    intro a
    obtain ⟨b,c,n,e⟩ := fr a
    have ne : (j c).val ≠ 0 := fun t => n (Subtype.ext t)
    have u : IsUnit (r (j c).val) := (((map_ne_zero_iff _ g.injective).mpr ne).isUnit.map τ)
    apply u.mul_right_cancel
    rw [← map_mul,← eq,← map_mul,
      show algebraMap F N a * (j c).val = (j b).val from congrArg Subtype.val e,eq]
  intro a
  rw [RingHom.comp_apply,reduce_change,w.red,RingHom.comp_apply,w.red]

end Taylor

end Infinitesimal

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
