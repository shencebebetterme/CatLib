/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:11:22 +08:00
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Totient

/-! # Local generators and signs at a squarefree odd modulus -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} [NeZero N]

theorem prime_ext (sf : Squarefree N) {x y : ZMod N}
    (h : ∀ q : ℕ, q.Prime → ∀ d : q ∣ N, ZMod.castHom d (ZMod q) x = ZMod.castHom d (ZMod q) y) :
    x = y := by
  let k := (x-y).val
  have dv : N ∣ k := by
    by_cases e : k = 0
    · rw [e];exact dvd_zero _
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sf]
    apply (Nat.prod_primeFactors_dvd_iff e).mpr
    intro q hq
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,e⟩
    rw [← ZMod.natCast_eq_zero_iff]
    unfold k
    rw [← map_natCast (ZMod.castHom d (ZMod q)),ZMod.natCast_zmod_val,map_sub,h q pr d,sub_self]
  have eq := (ZMod.natCast_eq_zero_iff k N).mpr dv
  unfold k at eq
  rw [ZMod.natCast_zmod_val] at eq
  exact sub_eq_zero.mp eq

theorem generator (sf : Squarefree N) {p m : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (hm : N = p*m) (d : p ∣ N) :
    ∃ v : (ZMod N)ˣ, (∃ k : ZMod N, 1+(m:ZMod N)^2*k = (v:ZMod N)) ∧
      v^p = v ∧ orderOf (v^2) = p/2 ∧
      ZMod.castHom d (ZMod p) (↑(v^(p/2)) : ZMod N) = -1 ∧
      ∀ q : ℕ, q.Prime → ∀ e : q ∣ N, q ≠ p →
        ZMod.castHom e (ZMod q) (↑(v^(p/2)) : ZMod N) = 1 := by
  let := Fact.mk hp
  have cop := Nat.coprime_of_squarefree_mul (hm ▸ sf : Squarefree (p*m))
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp] at ha
  have ord : orderOf (a:ZMod p) = p-1 := (orderOf_injective (Units.coeHom _)
    Units.val_injective a).trans ha
  let r := ZMod.castHom d (ZMod p)
  let b := ((a:ZMod p)-1)/(m:ZMod p)^2
  let x : ZMod N := 1 + (m:ZMod N)^2*b.val
  have rx : r x = a := by
    have nz := ((ZMod.isUnit_iff_coprime m p).mpr cop.symm).ne_zero
    unfold x
    rw [map_add,map_one,map_mul,map_pow,map_natCast,map_natCast,ZMod.natCast_zmod_val]
    unfold b
    rw [mul_div_cancel₀ _ (pow_ne_zero _ nz),add_sub_cancel]
  have rest (q : ℕ) (pr : q.Prime) (e : q ∣ N) (ne : q ≠ p) : ZMod.castHom e (ZMod q) x = 1 := by
    have dv : q ∣ m := (pr.dvd_mul.mp (hm ▸ e : q ∣ p*m)).resolve_left
      (fun g => ne ((Nat.prime_dvd_prime_iff_eq pr hp).mp g))
    unfold x
    rw [map_add,map_one,map_mul,map_pow,map_natCast,(ZMod.natCast_eq_zero_iff m q).mpr dv]
    simp
  have xp : x^(p-1) = 1 := by
    apply prime_ext sf
    intro q pr e
    rw [map_pow,map_one]
    by_cases eq : q = p
    · subst q
      change r x ^ _ = _
      rw [rx,← ord,pow_orderOf_eq_one]
    rw [rest q pr e eq,one_pow]
  have pos : 0 < p-1 := by have := hp.two_le;omega
  have unit : IsUnit x := (isUnit_pow_iff pos.ne').mp (by rw [xp];exact isUnit_one)
  let v := unit.unit
  have per : v^(p-1) = 1 := Units.ext xp
  have vord : orderOf v = p-1 := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one per) (by
    rw [← ord,← rx]
    change orderOf (r (v:ZMod N)) ∣ _
    exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,
      Units.val_one,map_one]))
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two odd
  have de : p-1 = 2*(p/2) := by omega
  refine ⟨v,⟨b.val,rfl⟩,?_,?_,?_,?_⟩
  · conv_lhs => rw [show p = p-1+1 by omega,pow_succ,per,one_mul]
  · have up : orderOf (v^2) ∣ p/2 := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,← de,per])
    have low : orderOf v ∣ 2*orderOf (v^2) := orderOf_dvd_of_pow_eq_one (by rw [pow_mul,pow_orderOf_eq_one])
    rw [vord,de] at low
    exact Nat.dvd_antisymm up (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) low)
  · change r (↑(v^(p/2)):ZMod N) = _
    rw [Units.val_pow_eq_pow_val,show (v:ZMod N) = x from rfl,map_pow,rx]
    apply (sq_eq_one_iff.mp (show ((a:ZMod p)^(p/2))^2 = 1 by
      rw [← pow_mul,mul_comm,← de,← ord,pow_orderOf_eq_one])).resolve_left
    intro e
    have l := orderOf_dvd_of_pow_eq_one e
    rw [ord] at l
    have := Nat.le_of_dvd (by omega : 0 < p/2) l
    omega
  · intro q pr e ne
    rw [Units.val_pow_eq_pow_val,show (v:ZMod N) = x from rfl,map_pow,rest q pr e ne,one_pow]

theorem signs (sf : Squarefree N) (odd : Nat.Coprime 2 N)
    (P : (ZMod N)ˣ → Prop) (one : P 1) (mul : ∀ v w, P v → P w → P (v*w))
    (loc : ∀ p m : ℕ, p.Prime → N = p*m → ∀ v : (ZMod N)ˣ,
      (∃ k : ZMod N, 1+(m:ZMod N)^2*k = (v:ZMod N)) → v^p = v →
      orderOf (v^2) = p/2 → P (v^(p/2))) (v : (ZMod N)ˣ) (hv : v^2 = 1) : P v := by
  suffices step : ∀ s : Finset ℕ, s ⊆ N.primeFactors → ∀ w : (ZMod N)ˣ, w^2 = 1 →
      (∀ q : ℕ, q.Prime → ∀ d : q ∣ N, q ∉ s → ZMod.castHom d (ZMod q) (w:ZMod N) = 1) →
      P w from step _ (Finset.Subset.refl _) v hv (fun q pr d h =>
        (h (Nat.mem_primeFactors.mpr ⟨pr,d,NeZero.ne _⟩)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ w _ h
    have eq : w = 1 := by
      apply Units.ext
      apply prime_ext sf
      intro q pr d
      rw [Units.val_one,map_one,h q pr d (by simp)]
    exact eq.symm ▸ one
  | @insert p s ns ih =>
    intro sub w hw h
    have sub' := (Finset.insert_subset_iff.mp sub).2
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp ((Finset.insert_subset_iff.mp sub).1)
    let := Fact.mk pr
    let r := ZMod.castHom d (ZMod p)
    have sqw : r (w:ZMod N)^2 = 1 := by rw [← map_pow,← Units.val_pow_eq_pow_val,hw,Units.val_one,map_one]
    rcases sq_eq_one_iff.mp sqw with e|e
    · apply ih sub' w hw
      intro q hq dq nz
      by_cases eq : q = p
      · subst q;exact e
      exact h q hq dq (by simp [eq,nz])
    obtain ⟨m,hm⟩ := d
    have dv : p ∣ N := ⟨m,hm⟩
    have ne : p ≠ 2 := by
      intro he
      subst p
      exact (by decide : ¬ Nat.Coprime 2 2) (odd.of_dvd_right dv)
    obtain ⟨a,k,per,ord,neg,other⟩ := generator sf pr ne hm dv
    let b := a^(p/2)
    have pb : P b := loc p m pr hm a k per ord
    have bb : b^2 = 1 := by unfold b;rw [pow_right_comm,← ord,pow_orderOf_eq_one]
    have prod : P (w*b) := by
      apply ih sub' _ (by rw [mul_pow,hw,bb,mul_one])
      intro q hq dq nz
      rw [Units.val_mul,map_mul]
      by_cases eq : q = p
      · subst q
        change r (w:ZMod N)*r (b:ZMod N) = 1
        rw [e,show r (b:ZMod N) = -1 from neg,neg_mul_neg,one_mul]
      rw [h q hq dq (by simp [eq,nz]),one_mul]
      exact other q hq dq eq
    simpa only [mul_assoc,← sq,bb,mul_one] using mul _ _ prod pb

end CatLib.TranslationSpectrum
