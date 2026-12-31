/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:37:36 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitMembership

/-! # Linear certificates modulo the cocycle equations

An operator has image in the prescribed range on all simultaneous
solutions exactly when it is a sum of a map into that range and linear
combinations of the defining equations. The index set may be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
variable {X Y Z I : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

variable {U G : Type} [AddCommGroup U] [Module ℂ U]


def defects (L : I → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y) :
    (X →ₗ[ℂ] U) ⊕ (I × Dual ℂ Z × Y) → X →ₗ[ℂ] Y :=
  Sum.elim (fun t => B.comp t) (fun p => (p.2.1.comp (L p.1)).smulRight p.2.2)

theorem vanishing [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (L : I → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y) (M : X →ₗ[ℂ] Y)
    (h : ∀ x, (∀ i, L i x = 0) → M x = 0) :
    M ∈ Submodule.span ℂ (range (defects L B)) := by
  let b := finBasis ℂ Y
  have e : M = ∑ i, ((b.coord i).comp M).smulRight (b i) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact (b.sum_repr (M x)).symm
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  let f (p : I × Dual ℂ Z) := p.2.comp (L p.1)
  have m : (b.coord i).comp M ∈ Submodule.span ℂ (range f) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have z : ∀ j, L j x = 0 := fun j => (forall_dual_apply_eq_zero_iff ℂ _).mp
      (fun l => (Submodule.mem_iInf _).mp hx (j,l))
    rw [LinearMap.mem_ker,LinearMap.comp_apply,h x z,map_zero]
  let k : Dual ℂ X →ₗ[ℂ] (X →ₗ[ℂ] Y) := LinearMap.smulRightₗ.flip (b i)
  have le : Submodule.span ℂ (range f) ≤
      (Submodule.span ℂ (range (defects L B))).comap k := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,l⟩,rfl⟩
    exact Submodule.subset_span (mem_range_self (f := defects L B) (.inr (j,l,b i)))
  exact le m

theorem defects_iff [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (L : I → X →ₗ[ℂ] Z) (B : U →ₗ[ℂ] Y) (M : X →ₗ[ℂ] Y) :
    M ∈ Submodule.span ℂ (range (defects L B)) ↔
      ∀ x, (∀ i, L i x = 0) → ∃ u, M x = B u := by
  constructor
  · intro h x hx
    have le : Submodule.span ℂ (range (defects L B)) ≤
        B.range.comap (LinearMap.applyₗ x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t|⟨i,l,y⟩,rfl⟩
      · exact ⟨t x,rfl⟩
      refine ⟨0,?_⟩
      change B 0 = l (L i x) • y
      rw [hx,map_zero,map_zero,zero_smul]
    obtain ⟨u,e⟩ := le h
    exact ⟨u,e.symm⟩
  intro h
  obtain ⟨s,hs⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨q,hq⟩ := s.exists_extend
  let T := q.comp M
  have m : B.comp T ∈ Submodule.span ℂ (range (defects L B)) :=
    Submodule.subset_span ⟨.inl T,rfl⟩
  have v : M - B.comp T ∈ Submodule.span ℂ (range (defects L B)) := by
    apply vanishing
    intro x hx
    obtain ⟨u,e⟩ := h x hx
    have w : q (B u) = s (B.rangeRestrict u) := LinearMap.congr_fun hq (B.rangeRestrict u)
    change M x - B (q (M x)) = 0
    rw [e,w,sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs (B.rangeRestrict u))).symm
  exact (Submodule.sub_mem_iff_left _ m).mp v

end CatLib.Frobenius.Growth.Torus
