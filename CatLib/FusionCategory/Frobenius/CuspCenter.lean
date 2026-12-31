/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:23:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CuspSpecialization

/-! # A special valuation centered at the prescribed horizontal section -/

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


variable {A L B : Type} [CommRing A] [Field L] [Field B]

theorem center_of_factor (ψ : A →+* L) (ι : B →+* L) (f : A →+* B)
    (lift : ∀ b, ∃ a, f a = b ∧ ψ a = ι b)
    (le : RingHom.ker ψ ≤ RingHom.ker f) :
    ∃ P : ValuationSubring L, (∀ b, ι b ∈ P) ∧
      ∀ a, P.valuation (ψ a - ι (f a)) < 1 := by
  have h : RingHom.ker ψ.rangeRestrict ≤ RingHom.ker f := fun x e =>
    le (show ψ x = 0 from congrArg Subtype.val (show ψ.rangeRestrict x = 0 from e))
  let p := ψ.rangeRestrict.liftOfSurjective ψ.rangeRestrict_surjective ⟨f,h⟩
  obtain ⟨P,m,u⟩ := center ψ.range.subtype_injective p
  refine ⟨P,fun b => ?_,fun a => ?_⟩
  · obtain ⟨x,_,e⟩ := lift b
    rw [← e]
    exact m (ψ.rangeRestrict x)
  obtain ⟨x,e,q⟩ := lift (f a)
  rw [← q,← map_sub]
  exact (u (ψ.rangeRestrict (a-x))).mpr (by
    unfold p
    rw [RingHom.liftOfSurjective_comp_apply]
    change f (a-x) = 0
    rw [map_sub,e,sub_self])

variable {D : Subring N}
    {J : Type} {z : J → N} {b : MvPolynomial J V}

theorem Cusp.center [Finite G] [IsAlgClosed k] (a : Cusp V U (integralRing D))
    (h : constants k U) (d : Tests V z ρ D b W) (st : Stable ρ W.toSubring)
    (q : ResidueField W →+* L) :
    ∃ P : ValuationSubring L, (∀ c, q (d.gauss.above.embed c) ∈ P) ∧
      ∀ x, P.valuation (q (reduce (int_le d.below) x) -
        q (d.gauss.above.embed (a.special x))) < 1 := by
  apply center_of_factor (q.comp (reduce (int_le d.below))) (q.comp d.gauss.above.embed)
  · intro b
    obtain ⟨c,rfl⟩ := residue_surjective b
    let x : integralRing D := ⟨_,base_int (d.chart.le (poly_scalar _ _ c))⟩
    refine ⟨x,congrArg (residue V) (a.constant h c x rfl),?_⟩
    rw [RingHom.comp_apply,RingHom.comp_apply,d.gauss.above.embed_spec]
    rfl
  intro x m
  exact a.factor h d st ((map_eq_zero_iff _ q.injective).mp m)

theorem Cusp.zero (a : Cusp V U D) (h : constants k U)
    (x : D) (v : U.valuation x.val < 1) : a.special x = 0 := by
  have f := a.small x
  rw [U.valuation.map_sub_swap] at f
  have e := (U.valuation.map_add _ _).trans_lt (max_lt f v)
  rw [sub_add_cancel] at e
  have t : a.eval x = 0 := Subtype.ext (by
    by_contra q
    exact e.ne (h.val q))
  rw [special,RingHom.comp_apply,t,map_zero]

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
