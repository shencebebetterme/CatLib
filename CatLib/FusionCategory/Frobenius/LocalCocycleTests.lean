/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:15:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeProEll

/-! # Finite tests for a cocycle on an inertia subgroup

Separate a translation in the affine action by a finite quotient
of the whole group. The linear action is trivial on inertia, so its
image in this quotient must be an ℓ-group. The same quotient kills
every prescribed element on which both actions are trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {B V : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B] {ℓ : ℕ} [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}

theorem separate_kernel (K : Subgroup B) [K.Normal] (c : IsClosed (K : Set B))
    {x : B} (ne : x ∉ K) : ∃ N : OpenNormalSubgroup B, K ≤ N.toSubgroup ∧ x ∉ N := by
  obtain ⟨H,u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (c.isOpen_compl.preimage ((continuous_const (y := x)).mul continuous_inv))
    (show x * (1 : B)⁻¹ ∉ K by simpa using ne)
  let N : OpenNormalSubgroup B := ⟨⟨K ⊔ H.toSubgroup,
    Subgroup.isOpen_mono le_sup_right H.isOpen⟩,inferInstance⟩
  refine ⟨N,le_sup_left,fun m => ?_⟩
  obtain ⟨a,ha,b,hb,e⟩ := Subgroup.mem_sup_of_normal_right.mp (show x ∈ K ⊔ H.toSubgroup from m)
  exact (show x*b⁻¹ ∉ K from u hb) (by rw [← e,mul_inv_cancel_right]; exact ha)

theorem adicCocycles.finite_test (c : PlaceContinuous κ.toRingHom α)
    (I : Subgroup B) [CompactSpace I] (triv : ∀ x ∈ I, α x = 1)
    (z : adicCocycles κ.toRingHom α) {x : B} (ne : eval x z ≠ 0) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : B →* Q), IsOpen (f.ker : Set B) ∧
      IsPGroup ℓ (I.map f) ∧ (∀ g, α g = 1 → eval g z = 0 → f g = 1) ∧ f x ≠ 1 := by
  let K := TwistQuotient.kernel z.val
  have cl : IsClosed (K : Set B) :=
    (c.closed_equal (.const 1)).inter (z.property.closed_equal (.const 0))
  obtain ⟨N,le,h⟩ := separate_kernel K cl (x := x) fun m => ne m.2
  let f := QuotientGroup.mk' N.toSubgroup
  have o : IsOpen (f.ker : Set B) := by rw [QuotientGroup.ker_mk']; exact N.isOpen
  have kill (g : B) (a : α g = 1) (b : eval g z = 0) : f g = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (le ⟨a,b⟩)
  refine ⟨_,inferInstance,inferInstance,f,o,?_,kill,fun e => h ((QuotientGroup.eq_one_iff _).mp e)⟩
  let j := f.comp I.subtype
  let L : OpenNormalSubgroup I := ⟨⟨j.ker,o.preimage continuous_subtype_val⟩,inferInstance⟩
  have p : IsPGroup ℓ (I ⧸ L.toSubgroup) := by
    apply ell_finite
    intro q hq a g u
    exact kill g (triv _ g.property) (primary_cocycle_zero
      ((Nat.coprime_primes Fact.out hq).mpr a) z.val z.property g
      (u.map I.subtype continuous_subtype_val) (triv _ g.property))
  have e : j.range = I.map f := by rw [MonoidHom.range_comp,Subgroup.range_subtype]
  rw [← e]
  exact p.of_equiv (QuotientGroup.quotientKerEquivRange j)

end CatLib.Frobenius.External.Companion
