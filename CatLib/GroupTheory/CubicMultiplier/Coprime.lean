/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:53:58 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Local
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! # The three-primary obstruction at levels not divisible by nine -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup Matrix CongruenceProjection
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

universe u

theorem generators {n : ℕ} [NeZero n] (K : Subgroup SL(2,ZMod n))
    (hs : inversion (ZMod n) ∈ K) (ht : upper 1 ∈ K) : K = ⊤ := by
  have key : (⊤ : Subgroup SL(2,ℤ)) ≤ K.comap (reduction n) := by
    rw [← SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
    rintro x (rfl | hx)
    · rwa [SetLike.mem_coe,mem_comap,reduction_inversion]
    obtain rfl := Set.mem_singleton_iff.mp hx
    rwa [SetLike.mem_coe,mem_comap,reduction_translation]
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := reduction_surjective n x
  exact key (mem_top g)

theorem upper_zero (R : Type) [CommRing R] : upper (0 : R) = 1 := by
  apply Subtype.ext
  change !![1,(0:R);0,1] = 1
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem inversion_four (R : Type) [CommRing R] : inversion R ^ 4 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow]
  change !![0,(-1:R);1,0] ^ 4 = 1
  rw [show 4 = 2*2 by rfl, pow_mul, pow_two, pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem generatedAway {n : ℕ} [NeZero n] (h : ¬ 3 ∣ n) : GeneratedAway SL(2,ZMod n) := by
  intro K hk
  apply generators K (hk _ 4 (by decide) (inversion_four _))
  apply hk _ n h
  rw [upper_pow, ZMod.natCast_self, mul_zero,upper_zero]

def crt {m n : ℕ} (d : Nat.Coprime m n) :
    SL(2,ZMod (m*n)) ≃* SL(2,ZMod m) × SL(2,ZMod n) := by
  let e := ZMod.chineseRemainder d
  let l := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let r := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  let f := (Matrix.SpecialLinearGroup.map (n := Fin 2) l).prod
    (Matrix.SpecialLinearGroup.map r)
  apply MulEquiv.ofBijective f
  constructor
  · intro x y eq
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact e.injective (Prod.ext
      (congrArg (fun z => z.1.val i j) eq)
      (congrArg (fun z => z.2.val i j) eq))
  · rintro ⟨x,y⟩
    let A : Matrix (Fin 2) (Fin 2) (ZMod (m*n)) := Matrix.of fun i j => e.symm (x i j,y i j)
    have hl : l.mapMatrix A = x.val := by
      ext i j; exact congrArg Prod.fst (e.apply_symm_apply (x i j,y i j))
    have hr : r.mapMatrix A = y.val := by
      ext i j; exact congrArg Prod.snd (e.apply_symm_apply (x i j,y i j))
    have hd : A.det = 1 := by
      apply e.injective
      rw [map_one]
      exact Prod.ext (show l A.det = 1 by rw [l.map_det,hl,x.property])
        (show r A.det = 1 by rw [r.map_det,hr,y.property])
    exact ⟨⟨A,hd⟩,Prod.ext (Subtype.ext hl) (Subtype.ext hr)⟩

theorem good_base (n : ℕ) (hn : ¬ 9 ∣ n) : Good.{u} SL(2,ZMod n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact (hn (dvd_zero _)).elim
  | prime_pow p n hp =>
    let : Fact p.Prime := ⟨hp⟩
    cases n with
    | zero =>
      rw [pow_zero]
      have : Subsingleton SL(2,ZMod 1) :=
        ⟨fun x y => Matrix.SpecialLinearGroup.ext _ _ (fun _ _ => Subsingleton.elim _ _)⟩
      intro E _ f _ cent
      exact ⟨⊤,by simp,fun _ => ⟨0,Subsingleton.elim _ _⟩,fun x y _ _ =>
        mem_center_iff.mp (cent y (Subsingleton.elim _ _)) x⟩
    | succ n =>
      by_cases h : 3 ∣ p
      · have e := (Nat.dvd_prime hp).mp h |>.resolve_left (by decide)
        subst p
        cases n with
        | zero => rw [pow_one]; exact good_three
        | succ n => exact (hn (pow_dvd_pow 3 (by omega : 2 ≤ n+1+1))).elim
      exact good_prime_power (by omega) h
  | coprime a b ha hb cop ia ib =>
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    specialize ia (fun d => hn (dvd_mul_of_dvd_left d _))
    specialize ib (fun d => hn (dvd_mul_of_dvd_right d _))
    by_cases d : 3 ∣ a
    · have h : ¬ 3 ∣ b := fun db => hn (mul_dvd_mul d db)
      exact Good.of_equiv ((crt cop).trans MulEquiv.prodComm) (Good.prod ib ia (generatedAway h))
    exact Good.of_equiv (crt cop) (Good.prod ia ib (generatedAway d))

end CatLib.CubicMultiplier
