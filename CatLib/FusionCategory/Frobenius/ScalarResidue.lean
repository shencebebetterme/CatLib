/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:37:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OneResidue
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.PGroup

/-! # The one-puncture relation on scalar characters

If every character to a cyclic ℓ-group vanishes on a meridian, so
does every continuous additive ℓ-adic character. Reduce the compact
image modulo an open ball and separate the resulting finite abelian
group by its cyclic projections.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Multiplicative Set Filter Topology

variable {B : Type} [Group B] [TopologicalSpace B] {D : Set B} {t : B}
  {ℓ : ℕ} [Fact ℓ.Prime]

def CyclicRelation (ℓ : ℕ) (D : Set B) (t : B) : Prop :=
  ∀ (n : ℕ) (f : B →* Multiplicative (ZMod (ℓ^n))),
    IsOpen (f.ker : Set B) → (∀ g ∈ D, f g = 1) → f t = 1

variable [IsTopologicalGroup B] [CompactSpace B]

theorem CyclicRelation.finite {A : Type} [CommGroup A] (h : CyclicRelation ℓ D t)
    (f : B →* A) (o : IsOpen (f.ker : Set B)) (m : ∀ g ∈ D, f g = 1)
    (k : ∃ r : ℕ, f t ^ ℓ^r = 1) : f t = 1 := by
  have : Finite (B ⧸ f.ker) := Subgroup.quotient_finite_of_isOpen _ o
  have : Finite f.range := Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange f).surjective
  obtain ⟨I,_,p,hp,n,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive f.range)
  classical
  let π (i : I) : f.range →* Multiplicative (ZMod (p i ^ n i)) :=
    ((DirectSum.component ℤ _ _ i).toAddMonoidHom.comp e.toAddMonoidHom).toMultiplicative
  have z (i : I) : π i (f.rangeRestrict t) = 1 := by
    let u := (π i).comp f.rangeRestrict
    have he (g) (hg : f g = 1) : u g = 1 :=
      (congrArg (π i) (show f.rangeRestrict g = 1 from Subtype.ext hg)).trans (map_one _)
    by_cases a : p i = ℓ
    · have y : CyclicRelation (p i) D t := a.symm ▸ h
      exact y (n i) u (Subgroup.isOpen_mono (fun g hg => he g hg) o) (fun g hg => he g (m g hg))
    obtain ⟨r,hr⟩ := k
    have s : u t ^ ℓ^r = 1 := by rw [← map_pow]; exact he _ (by rw [map_pow,hr])
    have d : orderOf (u t) ∣ p i ^ n i := by
      simpa only [Nat.card_congr (toAdd : Multiplicative (ZMod (p i ^ n i)) ≃ _),
        Nat.card_zmod] using orderOf_dvd_natCard (u t)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (((Nat.coprime_primes (hp i) Fact.out).mpr a).pow (n i) r) d
      (orderOf_dvd_of_pow_eq_one s))
  have eq : e (Additive.ofMul (f.rangeRestrict t)) = 0 := by
    ext i
    exact congrArg toAdd (z i)
  exact congrArg Subtype.val
    (show f.rangeRestrict t = 1 from Additive.ofMul.injective (e.injective (eq.trans (map_zero e).symm)))

theorem ell_norm (ℓ : ℕ) [Fact ℓ.Prime] : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem CyclicRelation.scalar (h : CyclicRelation ℓ D t) (κ : ℂ ≃+* PadicAlgCl ℓ) :
    ScalarRelation κ.toRingHom D t := by
  intro f c a m
  have zero : f 1 = 0 := add_left_cancel ((a 1 1).symm.trans (by rw [one_mul,add_zero]))
  by_contra ne
  let b := ‖κ (f t)‖
  have pos : 0 < b := norm_pos_iff.mpr ((map_ne_zero_iff _ κ.injective).mpr ne)
  let S : AddSubgroup (PadicAlgCl ℓ) := {
    carrier := {x | ‖x‖ < b}
    zero_mem' := by simpa using pos
    add_mem' := fun h k => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)
    neg_mem' := fun e => by simpa using e }
  let j := QuotientAddGroup.mk' S
  let u : B →* Multiplicative (PadicAlgCl ℓ ⧸ S) := {
    toFun g := ofAdd (j (κ (f g)))
    map_one' := by simp [zero]
    map_mul' x y := by rw [a,map_add,map_add,ofAdd_add] }
  have iff (g) : u g = 1 ↔ ‖κ (f g)‖ < b :=
    (QuotientAddGroup.eq_zero_iff (κ (f g))).trans Iff.rfl
  have op : IsOpen (u.ker : Set B) := by
    have e : (u.ker : Set B) = {g | ‖κ (f g)‖ < b} := Set.ext iff
    rw [e]
    exact isOpen_lt (c (LinearMap.id : End ℂ ℂ)).norm continuous_const
  apply lt_irrefl b
  apply (iff t).mp
  apply h.finite u op (fun g hg => (iff g).mpr (by rw [m g hg,map_zero,norm_zero]; exact pos))
  have lt := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (ell_norm ℓ)
  obtain ⟨r,hr⟩ := (lt.eventually (gt_mem_nhds zero_lt_one)).exists
  have p (n : ℕ) : f (t ^ n) = n • f t := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [pow_succ,a,ih,add_smul,one_smul]
  refine ⟨r,?_⟩
  rw [← map_pow,iff,p,nsmul_eq_mul,map_mul,map_natCast,Nat.cast_pow,norm_mul,norm_pow]
  exact mul_lt_of_lt_one_left pos hr

end CatLib.Frobenius.External.Companion
