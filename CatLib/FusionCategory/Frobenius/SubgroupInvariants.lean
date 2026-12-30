/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:22:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalExtension

/-! # Invariants after passing to a finite cover

Suppose a normal domain inside an integral extension is preserved by
the group, with the given finite action, and contains the invariants.
An invariant of the kernel is rational over that domain. To isolate
one summand in the orbit sum we multiply by differences separating
the identity from the other translates. This uses no division by the
order of the finite group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical

variable {R S G F : Type} [CommRing R] [CommRing S] [IsDomain S]
  [Group G] [MulSemiringAction G S] [Group F]

theorem clear_denominator [IsDomain R] [IsIntegrallyClosed R] [Algebra R S]
    (hi : Function.Injective (algebraMap R S)) {s : S} (hs : IsIntegral R s)
    {d : S} (hd : d ∈ (algebraMap R S).range) (ne : d ≠ 0)
    (m : s * d ∈ (algebraMap R S).range) :
    s ∈ (algebraMap R S).range := by
  obtain ⟨b,rfl⟩ := hd
  obtain ⟨a,ha⟩ := m
  let K := FractionRing S
  let i := algebraMap S K
  have j : Function.Injective i := IsFractionRing.injective _ _
  let f : FractionRing R →ₐ[R] K :=
    { IsFractionRing.lift (K := FractionRing R) (g := i.comp (algebraMap R S)) (j.comp hi) with
      commutes' := fun x => IsFractionRing.lift_algebraMap _ x }
  let y := algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b
  have e : f y = i s := by
    unfold y
    rw [map_div₀,f.commutes,f.commutes]
    change i (algebraMap R S a) / i (algebraMap R S b) = _
    rw [ha,map_mul,mul_div_cancel_right₀ _ ((map_ne_zero_iff _ j).mpr ne)]
  have int : IsIntegral R y := by
    rw [← isIntegral_algHom_iff f f.injective,e]
    exact (isIntegral_algebraMap_iff (B := K)).mpr hs
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  exact ⟨c,j ((f.commutes c).symm.trans ((congrArg f hc).trans e))⟩

variable {π : G →* F} {A : Subring S}

omit [IsDomain S] in
theorem same_translate (s : S) (fixed : ∀ a, π a = 1 → a • s = s)
    {g h : G} (e : π g = π h) : g • s = h • s := by
  have m := fixed (h⁻¹ * g) (by rw [map_mul,map_inv,e,inv_mul_cancel])
  rw [mul_smul] at m
  exact inv_smul_eq_iff.mp m

omit [IsDomain S] in
theorem sum_invariants [Fintype F] (r : F → G) (hr : ∀ b, π (r b) = b)
    (s : S) (fixed : ∀ a, π a = 1 → a • s = s) (g : G) :
    g • (∑ b, r b • s) = ∑ b, r b • s := by
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft (π g))
  intro b
  rw [← mul_smul]
  exact same_translate _ fixed (by rw [map_mul,hr,hr]; rfl)

private theorem isolate [Fintype F] (r : F → G) (hr : ∀ b, π (r b) = b)
    (fix : ∀ g, π g = 1 ↔ ∀ a ∈ A, g • a = a)
    (stable : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (inv : ∀ s : S, (∀ g : G, g • s = s) → s ∈ A)
    {s : S} (fixed : ∀ a, π a = 1 → a • s = s)
    (t : Finset F) (ht : 1 ∉ t) :
    ∃ d : F → S, d 1 ≠ 0 ∧ d 1 ∈ A ∧ (∀ b ∈ t, d b = 0) ∧
      ∀ a ∈ A, (∑ b, (r b • (a*s)) * d b) ∈ A := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,one_ne_zero,A.one_mem,by simp,fun a ha => ?_⟩
    simp only [mul_one]
    exact inv _ (sum_invariants r hr _ (fun g e => by
      rw [smul_mul',(fix g).mp e _ ha,fixed g e]))
  | @insert x t _ ih =>
    obtain ⟨d,ne,m,z,u⟩ := ih (mt (Finset.mem_insert_of_mem) ht)
    have bad : ¬ ∀ a ∈ A, r x • a = a := by
      intro h
      exact ht ((hr x).symm.trans ((fix _).mpr h) ▸ Finset.mem_insert_self _ t)
    push Not at bad
    obtain ⟨b,hb,h⟩ := bad
    let c := r x • b
    have hc : c ∈ A := stable _ _ hb
    refine ⟨fun y => (r y • b - c) * d y,mul_ne_zero (sub_ne_zero.mpr ?_) ne,
      A.mul_mem (A.sub_mem (stable _ _ hb) hc) m,?_,fun a ha => ?_⟩
    · rw [(fix (r 1)).mp (hr _) _ hb]
      exact h.symm
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · simp [c]
      simp only [z y hy,mul_zero]
    have e := A.sub_mem (u (b*a) (A.mul_mem hb ha)) (A.mul_mem hc (u a ha))
    rw [Finset.mul_sum,← Finset.sum_sub_distrib] at e
    convert e using 1
    apply Finset.sum_congr rfl
    intro y _
    simp only [smul_mul']
    ring

theorem finite_invariants [Fintype F] (onto : Function.Surjective π)
    (fix : ∀ g, π g = 1 ↔ ∀ a ∈ A, g • a = a)
    (stable : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (inv : ∀ s : S, (∀ g : G, g • s = s) → s ∈ A)
    {s : S} (fixed : ∀ a, π a = 1 → a • s = s) :
    ∃ d ∈ A, d ≠ 0 ∧ s*d ∈ A := by
  choose r hr using onto
  obtain ⟨d,ne,m,z,u⟩ := isolate r hr fix stable inv fixed
    (Finset.univ.erase 1) (Finset.notMem_erase _ _)
  refine ⟨d 1,m,ne,?_⟩
  have e := u 1 A.one_mem
  rw [Finset.sum_eq_single 1,one_mul,fixed _ (hr _)] at e
  · exact e
  · intro b hb h
    rw [z b (Finset.mem_erase.mpr ⟨h,hb⟩),mul_zero]
  simp

theorem kernel_invariants [IsDomain R] [IsIntegrallyClosed R] [Algebra R S]
    [Algebra.IsIntegral R S] [Finite F] (hi : Function.Injective (algebraMap R S))
    (fix : ∀ g, π g = 1 ↔ ∀ a : R, g • algebraMap R S a = algebraMap R S a)
    (stable : ∀ (g : G) (a : R), g • algebraMap R S a ∈ (algebraMap R S).range)
    (inv : ∀ s : S, (∀ g : G, g • s = s) → s ∈ (algebraMap R S).range)
    (s : S) (fixed : ∀ a : π.ker, a.val • s = s) : ∃ x, algebraMap R S x = s := by
  let := Fintype.ofFinite π.range
  have h (g : G) : π.rangeRestrict g = 1 ↔ ∀ a ∈ (algebraMap R S).range, g • a = a := by
    rw [← Subtype.val_inj]
    change π g = 1 ↔ _
    rw [fix]
    constructor
    · rintro k _ ⟨x,rfl⟩
      exact k x
    exact fun k x => k _ ⟨x,rfl⟩
  obtain ⟨d,m,ne,v⟩ := finite_invariants π.rangeRestrict_surjective h
    (fun g _ ⟨a,e⟩ => e ▸ stable g a) inv
    (s := s) (fun g e => fixed ⟨g,congrArg Subtype.val e⟩)
  exact clear_denominator hi (Algebra.IsIntegral.isIntegral s) m ne v

end CatLib.Frobenius.External.Companion.Affine
