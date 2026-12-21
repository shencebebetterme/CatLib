/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:47:04 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.QuadraticSign
public import CatLib.GroupTheory.CharacterCount

/-! # Transformation rule for the sign in cyclic coordinates -/
@[expose] public section
noncomputable section
namespace CatLib.QuadraticSign
open AbelianThreeCocycle
variable {B A k : Type*} [CommGroup B] [CommGroup A] [Finite B] [Finite A]
  [Field k] [IsAlgClosed k] [CharZero k]

omit [Finite B] [IsAlgClosed k] [CharZero k] in
theorem odd_trivial (o : Odd (Nat.card B)) (χ : B →* kˣ) (h : ∀ x, χ x * χ x = 1) :
    χ = 1 := by
  obtain ⟨m,e⟩ := o
  apply MonoidHom.ext
  intro x
  have a : χ x ^ Nat.card B = 1 := by rw [← map_pow,pow_card_eq_one',map_one]
  rwa [e,pow_succ,pow_mul,pow_two,h,one_pow,one_mul] at a

theorem generator_half {g : B} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {χ : B →* kˣ} (hc : ∀ x, x ∈ Subgroup.zpowers χ)
    {n : ℕ} (en : Nat.card B = 2*n) : χ g ^ n = -1 := by
  have sq : (χ g ^ n : kˣ) ^ 2 = 1 := by
    rw [← pow_mul,mul_comm,← en,← map_pow,pow_card_eq_one',map_one]
  have ne : χ g ^ n ≠ 1 := by
    intro e
    have zero : χ ^ n = 1 := by
      apply MonoidHom.ext
      intro x
      obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      rw [map_zpow,MonoidHom.pow_apply,e,one_zpow,MonoidHom.one_apply]
    have l := orderOf_le_of_pow_eq_one (x := χ) (show 0 < n by
      have := Nat.card_pos (α := B)
      omega) zero
    rw [orderOf_eq_card_of_forall_mem_zpowers hc,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity] at l
    have := Nat.card_pos (α := B)
    omega
  have sq' : ((χ g ^ n : kˣ) : k) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val,sq]; rfl
  exact Units.ext ((sq_eq_one_iff.mp sq').resolve_left fun h => ne (Units.ext h))

theorem powers {g : B} (hg : ∀ x, x ∈ Subgroup.zpowers g) (x : B) :
    ∃ n : ℕ, g^n = x := mem_powers_iff_mem_zpowers.mpr (hg x)

theorem sign_map (f : A →* B) {χ : B →* kˣ} (hc : ∀ x, x ∈ Subgroup.zpowers χ)
    {ψ : A →* kˣ} (hd : ∀ x, x ∈ Subgroup.zpowers ψ)
    (s : ℕ) (hs : χ.comp f = ψ ^ s) [IsCyclic A] [IsCyclic B] (q : quadraticForms B kˣ) :
    sign (pullForm f q) = ((sign q).comp f) ^ s := by
  rcases Nat.even_or_odd (Nat.card A) with m|m
  case inr =>
    rw [odd_trivial m (sign (pullForm f q)) (sign_two _),odd_trivial m ((sign q).comp f)
      (fun x => sign_two q (f x)),one_pow]
  rcases Nat.even_or_odd (Nat.card B) with n|n
  case inr =>
    have e := odd_trivial n _ (sign_two q)
    obtain ⟨b,h⟩ := diagonal_of_sign q e
    let c : A →* A →* kˣ := MonoidHom.mk' (fun x => (b (f x)).comp f)
      fun x y => MonoidHom.ext fun z => by simp
    rw [sign_diagonal (pullForm f q) c (fun x => h (f x)),e,MonoidHom.one_comp,one_pow]
  obtain ⟨m,hm⟩ := m
  obtain ⟨n,hn⟩ := n
  rw [← two_mul] at hm hn
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := B)
  obtain ⟨a,ha⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨r,hr⟩ := powers hg (f a)
  let : Finite (B →* kˣ) := Finite.of_equiv _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B k).some.symm.toEquiv
  obtain ⟨t,ht⟩ := powers hc (bilinear q g)
  have e : χ (f a) = ψ a ^ s := DFunLike.congr_fun hs a
  have eq : sign (pullForm f q) a = ((sign q).comp f ^ s) a := by
    change q.val (f a) ^ Nat.card A = sign q (f a) ^ s
    rw [hm,pow_mul,pow_two,← bilinear_self,← hr,map_pow (bilinear q),← ht,
      MonoidHom.pow_apply,MonoidHom.pow_apply,map_pow (sign q),hr,e]
    change _ = ((q.val g ^ Nat.card B) ^ r) ^ s
    rw [hn,pow_mul,pow_two,← bilinear_self,← ht,MonoidHom.pow_apply]
    simp only [← pow_mul]
    rw [show s*t*r*m = m*(t*r*s) by ring,show t*n*r*s = n*(t*r*s) by ring,
      pow_mul (ψ a) m,pow_mul (χ g) n,generator_half ha hd hm,generator_half hg hc hn]
  apply MonoidHom.ext
  intro x
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha x)
  rw [map_zpow,map_zpow,eq]

end CatLib.QuadraticSign
