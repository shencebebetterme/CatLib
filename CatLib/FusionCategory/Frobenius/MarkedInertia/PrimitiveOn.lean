/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:18:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.CoveredPlace

/-! # Primitive inertia from nontrivial action in every smaller root cover
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000


variable {F : Type} [Field F] {p m : ℕ} {u y : AlgebraicClosure F}
    {I : Subgroup (Gal(AlgebraicClosure F/F))}

theorem inertia_character (pos : 0 < m) (nz : y ≠ 0)
    (base : ∀ g ∈ I, g (y^m) = y^m)
    (fix : ∀ g ∈ I, ∀ b, b^m = 1 → g b = b) :
    ∃ f : I →* rootsOfUnity m (AlgebraicClosure F), ∀ g : I, (f g).val.val = g.val y / y := by
  have : NeZero m := ⟨pos.ne'⟩
  have r (g : I) : (g.val y / y)^m = 1 := by
    rw [div_pow,← map_pow,base g g.2,div_self (pow_ne_zero m nz)]
  let a (g : I) := rootsOfUnity.mkOfPowEq _ (r g)
  refine ⟨MonoidHom.mk' a (fun g h => ?_),fun _ => rfl⟩
  apply rootsOfUnity.coe_injective
  change g.val (h.val y) / y = (g.val y / y) * (h.val y / y)
  rw [← fix _ g.2 _ (r h),map_div₀,mul_comm,div_mul_div_cancel₀ ((map_ne_zero g.val).mpr nz)]

theorem primitive_on_of_moves (nz : u ≠ 0) (base : ∀ g ∈ I, g u = u)
    (fix : ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∀ g ∈ I, ∀ b, b^m = 1 → g b = b)
    (moves : ∀ m : ℕ, 1 < m → ¬ p ∣ m → ∀ y, y^m = u → ∃ g ∈ I, g y ≠ y) :
    PrimitiveOn I p u := by
  intro m pos cop y hy
  have : NeZero m := ⟨pos.ne'⟩
  have ny : y ≠ 0 := fun e => nz (by rw [← hy,e,zero_pow pos.ne'])
  obtain ⟨f,eq⟩ := inertia_character (I := I) pos ny
    (by rw [hy]; exact base) (fix _ pos cop)
  obtain ⟨b,gen⟩ := IsCyclic.exists_monoid_generator (α := f.range)
  obtain ⟨t,ht⟩ := b.property
  let z := t.val y / y
  have r (s : I) : ∃ j : ℕ, z ^ j = s.val y / y := by
    obtain ⟨j,e⟩ := gen (f.rangeRestrict s)
    have v := congrArg (fun h : f.range => h.val.val.val) e
    change (b.val ^ j).val.val = (f s).val.val at v
    rw [← ht,rootsOfUnity.coe_pow,eq,eq] at v
    exact ⟨j,v⟩
  have o : z^m = 1 := by
    rw [show z = _ from (eq t).symm]
    rw [← rootsOfUnity.coe_pow,show (f t)^m = 1 from OneMemClass.coe_eq_one.mp (f t).prop]
    rfl
  obtain ⟨d,hd⟩ := orderOf_dvd_of_pow_eq_one o
  refine ⟨t.val,t.2,?_⟩
  have e : d = 1 := by
    by_contra ne
    have big : 1 < d := by
      have : 0 < d := Nat.pos_of_dvd_of_pos ⟨_,hd.trans (mul_comm _ _)⟩ pos
      omega
    obtain ⟨g,hg,ng⟩ := moves d big (fun e => cop (dvd_trans e ⟨_,hd.trans (mul_comm _ _)⟩))
      (y ^ orderOf z) (by rw [← pow_mul,← hd,hy])
    obtain ⟨j,ej⟩ := r ⟨g,hg⟩
    apply ng
    rw [map_pow,← div_eq_one_iff_eq (pow_ne_zero _ ny),← div_pow,← ej,← pow_mul,
      mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  rw [hd,e,mul_one]
  exact IsPrimitiveRoot.orderOf z

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
