/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:27:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndependentLifts
public import CatLib.FusionCategory.Frobenius.WittDifferences

/-! # The open where the differences and sum are invertible -/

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

def product (n : ℕ) (S : Type) [CommRing S] : MvPolynomial (Fin n) S :=
  ∏ b : Form n, form X b

theorem product_eval (e : S →+* R) (v : Fin n → R) :
    eval₂Hom e v (product n S) = ∏ b : Form n, form v b := by
  unfold product
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro b _
  rw [form_map,show (eval₂Hom e v) ∘ X = v by funext; simp]

variable {v : Fin n → R} {c : Form n → Rˣ} (val : ∀ d, (c d).val = form v d) (e : S →+* R)

include val

theorem direct (d) : form v d ∈ openBase e (weight c) := by
  have t := every c e d none
  rwa [show c none = 1 from Units.ext (val _),div_one,val] at t

theorem inverse (d) : ((c d)⁻¹).val ∈ openBase e (weight c) := by
  have t := every c e none d
  rwa [show c none = 1 from Units.ext (val _),one_div] at t

theorem coord_open (hn : IsUnit (n:S)) (i) : v i ∈ openBase e (weight c) := by
  let D := openBase e (weight c)
  have diff (j) : v i - v j ∈ D := by
    by_cases h : i = j
    · rw [h,sub_self]; exact D.zero_mem
    exact direct val e (some (some ⟨(i,j),h⟩))
  have m : e n * v i ∈ D := by
    rw [map_natCast,recover]
    exact D.add_mem (direct val e (some none)) (D.sum_mem fun j _ => diff j)
  obtain ⟨b,hb⟩ := hn.exists_left_inv
  have t := D.mul_mem (base_open _ _ (anyChoice _) (base_scalar _ _ _ b)) m
  rwa [← mul_assoc,← map_mul,hb,map_one,one_mul] at t

theorem parameters (hn : IsUnit (n:S)) (inj : Injective (eval₂Hom e v)) :
    Parameters e v (openBase e (weight c)) (product n S) := by
  let D := openBase e (weight c)
  let P := poly e v
  have le : P ≤ D := poly_le (fun b => base_open _ _ (anyChoice _) (base_scalar _ _ _ b))
    (coord_open val e hn)
  let u : Rˣ := ∏ b, c b
  have eq : u.val = eval₂Hom e v (product n S) := by
    simp only [u,Units.coe_prod,val,product_eval]
  have m : u.val ∈ P := ⟨_,eq.symm⟩
  refine ⟨inj,le,u,eq,le,m,?_,?_⟩
  · unfold u
    rw [← Finset.prod_inv_distrib,Units.coe_prod]
    exact D.prod_mem (fun d _ => inverse val e d)
  have f (d) : (c d).val ∈ P := by
    rw [val]
    refine ⟨form X d,?_⟩
    rw [form_map,show (eval₂Hom e v) ∘ X = v by funext; simp]
  have a : P ≤ powers P u m := fun _ h => ⟨0,by simpa⟩
  have b (d) : ((c d)⁻¹).val ∈ powers P u m := by
    refine ⟨1,?_⟩
    unfold u
    rw [pow_one,← Finset.mul_prod_erase _ c (Finset.mem_univ d),Units.val_mul,mul_right_comm,
      Units.mul_inv,one_mul,Units.coe_prod]
    exact P.prod_mem fun i _ => f i
  suffices D ≤ powers P u m from this
  apply iSup_le
  intro i
  refine generates _ _ (fun t => a (poly_scalar _ _ t)) ?_
  intro s j _
  rw [div_eq_mul_inv,Units.val_mul]
  exact (powers P u m).mul_mem (a (f _)) (b j)

omit val

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]

omit [PerfectRing K p] in
theorem witt_parameters (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) :
    Parameters (embed p k K) (coords p x) (openBase (embed p k K) (weight (forms p h hn)))
      (product n (W p k)) := by
  apply parameters (val_forms p h hn)
  · apply isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (n:W p k) ≠ 0
    rwa [map_natCast]
  apply lift_inj
  rwa [coords_eq]

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
