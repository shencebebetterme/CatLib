/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:33:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.FiniteShape

/-! # A common high pole gives the full disk
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing Polynomial
variable {k E l : Type} [Field k] [Field E] [Field l] {U : ValuationSubring E}
    {j : k →+* ResidueField U} {n : ℕ} {v : Fin n → k} {z : Fin n → E}
    {a b : Fin n}

open ColoredCoordinates ColoredCoordinates.RootFrame

variable {ι : Type*} {w : Fin n → ι} {f : Fin n → l[X]} {P : l[X]}

theorem pole_shape (good : Clean f) (edge : Edge n)
    (i : l[X] →+* E) (e : Injective i) (r : l →+* k)
    (h : ∀ a, Reads j (i (C a)) (r a))
    (small : ∀ g P : l[X], g.natDegree < P.natDegree → U.valuation (i g / i P) < 1) :
    HasShape j (i ∘ f) := by
  obtain ⟨g,u,P,d,pos,lt,rfl⟩ := good.infinity
  have nz : i P ≠ 0 := (map_ne_zero_iff _ e).mpr (ne_zero_of_natDegree_gt pos)
  have C₀ : Cluster univ (r ∘ u) (∑ a, r (u a)) := by
    refine ⟨(r.injective.comp d.inj).injOn,?_,fun _ no => (no (mem_univ _)).elim,?_⟩
    · exact fun _ no => (no (mem_univ _)).elim
    rw [← map_sum]
    exact (map_ne_zero r).mpr (d none)
  have lead (a) : Reads j (i (translate g u P a) / i P) (r (u a)) := by
    rw [translate,map_add,map_mul,add_div,mul_div_cancel_right₀ _ nz]
    simpa only [zero_add] using (Reads.small j (small _ _ (lt a))).add (h (u a))
  refine ⟨_,_,_,Scaled.pole (t := i P) C₀ ?_ nz lead ?_,Shape.infinity edge C₀⟩
  · simpa only [map_one] using Reads.small j (small 1 P (by simpa))
  rw [Finset.sum_div]
  exact reads_sum lead

theorem lift_reduction {A : Type} [CommRing A] (i : A →+* E) (m : ∀ a, i a ∈ U)
    (sur : Surjective j) : ∃ r : A →+* k, ∀ a, Reads j (i a) (r a) := by
  let b := RingEquiv.ofBijective j ⟨j.injective,sur⟩
  let u := i.codRestrict U.toSubring m
  exact ⟨b.symm.toRingHom.comp ((residue U).comp u),fun a =>
    ⟨u a,rfl,(b.apply_symm_apply _).symm⟩⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
