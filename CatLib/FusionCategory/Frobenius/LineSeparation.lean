/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:04:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineTaylor

/-! # Separating an inertia orbit by a line towards a constant point -/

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

variable {ι : Type}

theorem line_one (j : A →+* B) (v : ι → B) (d : ι → A) (f : MvPolynomial ι A) :
    (line j v d f).eval 1 = j (MvPolynomial.eval d f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [line]
  | add f g e t => rw [map_add,eval_add,e,t,map_add,map_add]
  | mul_X f i e =>
    rw [map_mul,eval_mul,e,map_mul,map_mul]
    simp [line]

theorem map_line (j : A →+* B) (v : ι → B) (d : ι → A)
    (f : MvPolynomial ι A) (e : B →+* E) :
    (line j v d f).map e = line (e.comp j) (e ∘ v) d f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [line]
  | add f g u t => rw [map_add,Polynomial.map_add,u,t,map_add]
  | mul_X f i u => rw [map_mul,Polynomial.map_mul,u,map_mul]; simp [line]

theorem mapLine (f : MvPolynomial J V) (c : J → V) :
    line (algebraMap k N) z (fun i => (c i).val) (MvPolynomial.map V.subtype f) =
      line (scalar V N) z c f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [line,scalar]
  | add f g e t => rw [map_add,map_add,e,t,map_add]
  | mul_X f i e => rw [map_mul,map_mul,e,map_mul]; simp [line,scalar]

theorem target [Infinite (IsLocalRing.ResidueField V)]
    {f : MvPolynomial J V} (n : MvPolynomial.map (IsLocalRing.residue V) f ≠ 0) :
    ∃ c : J → V, IsUnit (MvPolynomial.eval c f) := by
  by_contra! t
  apply n
  apply MvPolynomial.funext
  intro y
  choose c h using fun i => IsLocalRing.residue_surjective (y i)
  have eq : y = IsLocalRing.residue V ∘ c := funext fun i => (h i).symm
  rw [eq,map_zero]
  have a : IsLocalRing.residue V (MvPolynomial.eval c f) = 0 :=
    not_not.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (t c))
  rw [← a]
  clear n t a
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g e t => rw [map_add,map_add,e,t,map_add,map_add]
  | mul_X f i e => rw [map_mul,map_mul,e,map_mul,map_mul]; simp

theorem detect (p : A[X]) (f : A →+* E) [Nontrivial E] (u : IsUnit (p.eval 1))
    (deg : p.natDegree < q) : changeRing q f (cut q p) ≠ 0 := by
  intro e
  rw [change_cut,← map_zero (cut q),cut_eq] at e
  have v : p.map f = 0 := by
    ext i
    by_cases hi : i < q
    · exact e i hi
    rw [coeff_map,coeff_eq_zero_of_natDegree_lt (deg.trans_le (not_lt.mp hi)),map_zero,coeff_zero]
  apply (u.map f).ne_zero
  rw [← eval_map_apply,map_one,v,eval_zero]

theorem inert (a : B →+* B) (t : B →+* Truncated B q)
    (e : ∀ x, t (a x) = changeRing q a (t x))
    (ψ : B →+* E) (fix : ∀ x, ψ (a x) = ψ x)
    (x : B) : changeRing q ψ (t (a x - x)) = 0 := by
  rw [map_sub,e,map_sub,← RingHom.comp_apply,change_comp,show ψ.comp a = ψ from RingHom.ext fix,
    sub_self]

end Infinitesimal

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
