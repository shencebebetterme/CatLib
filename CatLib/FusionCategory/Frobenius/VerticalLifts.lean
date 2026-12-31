/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:16:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VerticalResidue
public import CatLib.FusionCategory.Frobenius.GeometricLifts

/-! # Conjugacy of maps on a stable Gauss valuation ring -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

variable {B : Type} [Field B]

theorem Gauss.agree (v : Gauss V W z) {u t : W →+* B}
    (c : ∀ a, u (v.above.i a) = t (v.above.i a))
    (vars : ∀ i, u ⟨_,v.vars i⟩ = t ⟨_,v.vars i⟩)
    (nz : ∀ a : W, W.valuation a.val = 1 → t a ≠ 0)
    {x : W} (m : x.val ∈ fixedField k z) : u x = t x := by
  obtain ⟨a,b,h,e⟩ := v.fraction m x.2
  let r := v.above.values v.vars
  have s : u.comp r = t.comp r := by
    apply MvPolynomial.ringHom_ext
    · intro d
      simp only [RingHom.comp_apply,r,Above.values,eval₂Hom_C,c]
    · intro i
      simp only [RingHom.comp_apply,r,Above.values,eval₂Hom_X',vars]
  have val (p) : (r p).val = atVars V z p := v.above.val v.vars p
  have ne : t (r b) ≠ 0 := nz _ ((val b ▸ h) : W.valuation (r b).val = 1)
  have eq : x * r b = r a := Subtype.ext (by
    change x.val * (r b).val = (r a).val
    rw [val,val,e])
  apply mul_right_cancel₀ ne
  conv_lhs => rhs; rw [← show u (r b) = t (r b) from DFunLike.congr_fun s b]
  rw [← map_mul,← map_mul,eq]
  exact DFunLike.congr_fun s a

theorem Gauss.match_lifts [Finite G] (v : Gauss V W z) (gal : Over ρ (fixedField k z))
    (h : Stable ρ W.toSubring) {u t : W →+* B}
    (c : ∀ a, u (v.above.i a) = t (v.above.i a))
    (vars : ∀ i, u ⟨_,v.vars i⟩ = t ⟨_,v.vars i⟩)
    (nz : ∀ a : W, W.valuation a.val = 1 → t a ≠ 0) :
    ∃ g, ∀ a : W, t (h.action g a) = u a := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let _ := MulSemiringAction.compHom W h.action
  apply Affine.conjugate_lifts (fun _ => IsLocallyConstant.of_discrete _) u t
  intro a fixed
  exact v.agree c vars nz ((gal.fixed _).mp (fun g => congrArg Subtype.val (fixed g)))

theorem Distinct.kill (d : Distinct ρ W) (s : Stable ρ W.toSubring) {q : ResidueField W →+* B}
    {g : G} (eq : ∀ a : W, q (residue W (s.action g a)) = q (residue W a)) :
    g = 1 := by
  apply d
  intro x hx
  let a : W := ⟨x,bounded_le hx⟩
  exact (W.valuation_lt_one_iff (s.action g a - a)).mp ((residue_eq_zero_iff _).mp
    (by rw [map_sub,q.injective (eq a),sub_self]))

variable {l K : Type} [Field l] [Field K] [Algebra l K] {y : J → K}
    [Algebra.IsAlgebraic (fixedField l y) K] [IsAlgClosed K]

theorem algebraic_embedding (q : B →+* K) (f : l →+* B)
    (c : ∀ a, q (f a) = algebraMap l K a) (v : ∀ i, y i ∈ q.fieldRange) :
    let _ := q.toAlgebra
    IsAlgClosure B K := by
  let _ := f.toAlgebra
  let r : B →ₐ[l] K := ⟨q,c⟩
  have u : fixedField l y ≤ r.fieldRange :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact v i)
  let e := RingEquiv.ofBijective (q.codRestrict r.fieldRange (fun a => ⟨a,rfl⟩))
    ⟨fun _ _ h => q.injective (congrArg Subtype.val h),by
      rintro ⟨b,a,rfl⟩
      exact ⟨a,rfl⟩⟩
  let j := e.symm.toRingHom.comp (IntermediateField.inclusion u).toRingHom
  let _ := j.toAlgebra
  let _ := q.toAlgebra
  have : IsScalarTower (fixedField l y) B K :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      congrArg Subtype.val (e.apply_symm_apply (IntermediateField.inclusion u a)).symm)
  exact ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := fixedField l y) B⟩

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
