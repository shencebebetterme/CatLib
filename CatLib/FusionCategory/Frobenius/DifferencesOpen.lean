/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:30:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TranslationParameters
public import CatLib.FusionCategory.Frobenius.SubcoverTests

/-! # The principal open with only pairwise differences inverted -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing
variable {i : Fin n} {V : ValuationSubring k} {W : ValuationSubring K} {v : Fin n → K}

def differences (i : Fin n) (R : Type) [CommRing R] : MvPolynomial (Fin n) R :=
  ∏ a : Edge n, (offset i X a.val.1 - offset i X a.val.2)

theorem difference_eval (e : S →+* R) (x : Fin n → R) (i : Fin n) :
    eval₂Hom e (separated i x) (differences i S) = ∏ a : Edge n, (x a.val.1 - x a.val.2) := by
  have t (j) : eval₂Hom e (separated i x) (offset i X j) = x j - x i := by
    rw [← offset_sep i]
    by_cases h : j = i <;> simp [offset,h]
  rw [differences,map_prod]
  exact Finset.prod_congr rfl fun a _ => by rw [map_sub,t,t,sub_sub_sub_cancel_right]

theorem difference_unit (r : Gauss V W x) (hn : (n:ResidueField V) ≠ 0) (i : Fin n) :
    W.valuation (atVars V (separated i x) (differences i V)) = 1 := by
  rw [atVars,difference_eval,map_prod]
  exact Finset.prod_eq_one fun a _ => form_unit r hn (some (some a))

theorem difference_open
    (i : Fin n) (h : AlgebraicIndependent k v) (ne : atVars V v (differences i V) ≠ 0) :
    ∃ D, Parameters (scalar V K) v D (differences i V) := by
  let P := poly (scalar V K) v
  let u := Units.mk0 _ ne
  have a : u.val ∈ P := ⟨differences i V,rfl⟩
  let D := powers P u a
  have le : P ≤ D := fun x hx => ⟨0,by simpa using hx⟩
  exact ⟨D,atVars_inj V h,le,u,rfl,le,a,⟨1,by rw [pow_one,Units.mul_inv]; exact P.one_mem⟩,
    fun _ h => h⟩

theorem differences_regular {D : Subring K} (i : Fin n)
    (h : ∀ a b, a ≠ b → (x a - x b)⁻¹ ∈ D) :
    (atVars V (separated i x) (differences i V))⁻¹ ∈ D := by
  rw [atVars,difference_eval,← Finset.prod_inv_distrib]
  exact D.prod_mem fun u _ => h _ _ u.2

variable {q : MvPolynomial (Fin n) k}

theorem differences_at (d : Divisor (separated i x) q W)
    (nd : ¬q ∣ MvPolynomial.map V.subtype (differences i V)) (ns : ¬q ∣ X i) :
    ∀ c, W.valuation (form x c) = 1 := by
  have a := d.unit nd
  rw [evaluate_map,atVars,difference_eval] at a
  have w (u v) : x u - x v ∈ W := by
    have t (j) : offset i (separated i x) j ∈ W := by
      unfold offset
      split
      · exact W.zero_mem
      rw [← aeval_X (R := k) (separated i x) j]
      exact d.mem _
    have r := W.toSubring.sub_mem (t u) (t v)
    rwa [offset_sep,offset_sep,sub_sub_sub_cancel_right] at r
  rintro (_|(_|b))
  · exact map_one _
  · have t := d.unit ns
    rwa [aeval_X,separated,ite_eq_left rfl] at t
  let f (e : Edge n) := x e.val.1 - x e.val.2
  change W.valuation (∏ e, f e) = 1 at a
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ b),map_mul] at a
  have p : (∏ x ∈ Finset.univ.erase b, f x) ∈ W :=
    W.toSubring.prod_mem (fun _ _ => w _ _)
  have t := (W.valuation_le_one_iff _).mpr p
  exact le_antisymm ((W.valuation_le_one_iff _).mpr (w _ _))
    (a.ge.trans (mul_le_of_le_one_right zero_le t))

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
