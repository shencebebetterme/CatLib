/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:30:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorMultiplicity

/-! # Internal packet twists preserve splitting of the two-letter action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Association Disk Sphere ColoredBraid Limits
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

variable {I : Type*} [Fintype I] {F : I → C} {L : Layout F X} {K : Layout F Y}
    {n r i j a b c d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GroupOf r n) V} {f : FreePair} {s : System C κ}
    {g h : GroupOf r n} {t : BraidingTwist C}

open Spectrum
local notation "T" => ordered r n

theorem order_t (r n i j : ℕ) : ((ordered r n).t i j)^r = 1 := by
  rw [ordered_t,← map_pow,meridian_order,map_one]

theorem central_pair {l : Ordered r 4 →* GroupOf r n} {u v w : GroupOf r n}
    (x : l (Four.zero r) = u) (y : l (Four.one r) = v) (i : Commute u w) (j : Commute v w)
    (g : Ordered r 4) : Commute (l g) w := by
  obtain ⟨a,rfl⟩ := Primitive.loops_onto r g
  rw [← Primitive.from_loops x y]
  exact (evaluate_commute i.symm j.symm _).symm

theorem crossing_frames {l : Ordered r 4 →* GroupOf r n}
    (x : l (Four.zero r) = (T).t a c) (y : l (Four.one r) = (T).t b d)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (dn : d ≤ n) :
    Four.Frames l ((T).t a b * (T).t b c)⁻¹ ((T).t b c * (T).t c d)⁻¹ := by
  have u := (T).apart ab le_rfl bc (cd.trans dn)
  have v := (T).apart bc le_rfl cd dn
  refine ⟨by rw [inv_pow,u.mul_pow,order_t,order_t,mul_one,inv_one],
    by rw [inv_pow,v.mul_pow,order_t,order_t,mul_one,inv_one],
    ((u.mul_right ((T).apart ab bc cd dn)).mul_left
      ((Commute.refl _).mul_right v)).inv_left.inv_right,?_,?_⟩
  · exact central_pair x y
      (((T).nested le_rfl ab bc (cd.trans dn)).mul_right
        ((T).nested ab bc le_rfl (cd.trans dn))).inv_right
      (((T).apart ab le_rfl (bc.trans cd) dn).symm.mul_right
        ((T).nested le_rfl bc cd dn)).inv_right
  exact central_pair x y
    (((T).nested ab bc le_rfl (cd.trans dn)).mul_right
      ((T).apart (ab.trans bc) le_rfl cd dn)).inv_right
    (((T).nested le_rfl bc cd dn).mul_right ((T).nested bc cd le_rfl dn)).inv_right

variable [FiniteDimensional ℂ V]

theorem pair_on_curve (s : PlaceContinuous κ.toRingHom ρ) {l : Ordered r 4 →* GroupOf r n}
    (x : l (Four.zero r) = g) (y : l (Four.one r) = h) :
    (pair ρ g h).IsSemisimpleRepresentation ↔
      Representation.IsSemisimpleRepresentation (ρ.comp l) := by
  have c : PlaceContinuous κ.toRingHom (pair ρ g h) := s.comp (evaluate _ _).continuous
  have e : (pair ρ g h).comp (External.Companion.incl _) =
      (ρ.comp l).comp (Coordinates.loops r) :=
    MonoidHom.ext fun w => congrArg ρ (Primitive.from_loops x y w)
  rw [discrete_ss c,e]
  exact RepresentationTheory.semisimple_iff_of_span_eq _ _
    (congrArg (Submodule.span ℂ) ((Primitive.loops_onto r).range_comp (ρ.comp l)))

theorem clean_pair (p : PlaceContinuous κ.toRingHom ρ) (hr : 0 < r)
    (ab : a < b) (bc : b < c) (cd : c < d) (dn : d ≤ n)
    (ss : (pair ρ (crossing T a b c) (crossing T b c d)).IsSemisimpleRepresentation) :
    (pair ρ ((T).t a c) ((T).t b d)).IsSemisimpleRepresentation := by
  obtain ⟨l,u,v⟩ := discrete_pair r ab bc cd dn
  let j := (External.Companion.incl (Ordered r n)).comp l
  have x : j (Four.zero r) = (T).t a c := by unfold j; rw [MonoidHom.comp_apply,u,ordered_t]
  have y : j (Four.one r) = (T).t b d := by unfold j; rw [MonoidHom.comp_apply,v,ordered_t]
  have m := crossing_frames x y ab.le bc.le cd.le dn
  obtain ⟨q,⟨i,k⟩,_⟩ := m.lift
  apply (pair_on_curve p x y).mpr
  apply (m.semisimple_iff hr q i k ρ).mp
  have i' : q (Four.zero r) = crossing T a b c := by rw [i,(m.fst _).eq,x]; rfl
  have k' : q (Four.one r) = crossing T b c d := by rw [k,(m.snd _).eq,y]; rfl
  exact (pair_on_curve p i' k').mp ss
end Cable


end CatLib.Frobenius.Growth
