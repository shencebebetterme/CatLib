/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:44:42 +08:00
-/
import integrations.gln.SpectralSamples

/-! # Unfolding the torus sum without polynomiality

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/WhittakerUnfolding/Lemmas and TorusSum.
The Euler coefficients are taken directly from the partial series.
No rationality is required of the lifted Satake parameters.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {n : ℕ}

def coeff (S : Finset (P ka K)) (A : Sat ka K Om) (e : ℤ) : Om :=
  if 0 ≤ e then PartialLSeriesCoeff S A e.toNat else 0

theorem series_euler (S : Finset (P ka K)) (x : P ka K) (hx : x ∈ S) (Φ : (Fin n → B.HDiv ka K) → Om) (c : P ka K → (Fin n → ℤ) → Om) (c0 : ∀ V ∉ S, c V 0 = 1)
    (c1 : ∀ V ∉ S, ∀ μ, c V μ ≠ 0 → 0 ≤ μ) (h1 : ∀ V ∉ S, ∀ a μ, (∀ i, a i V = 0) → Φ (a + sg V μ) = c V μ * Φ a)
    (h2 : ∀ a, Φ a ≠ 0 → ∀ z ∈ S, z ≠ x → ∀ i, a i z = 0) (h3 : ∀ μ, Φ (sg x μ) ≠ 0 → 0 ≤ μ) (d : ℤ) (hf : {a | hd a n = d ∧ Φ a ≠ 0}.Finite) (A : Sat ka K Om)
    (eu : ∀ e : ℕ, ∑ᶠ (a : Fin n → PadicSections.B.HDiv ka K) (_ : (∀ i, Off S (a i)) ∧ hd a n = e), (∏ᶠ (V) (_ : V ∉ S), c V fun i => a i V) = coeff S A e) :
    ∑ᶠ (a) (_ : hd a n = d), Φ a = ∑ᶠ m : ℕ, coeff S A (d - m * x.deg) * ∑ᶠ (μ : Fin n → ℤ) (_ : 0 ≤ μ ∧ ∑ i, μ i = m), Φ (sg x μ) := by
  have eu' : ∀ e : ℤ, ∑ᶠ (a : Fin n → PadicSections.B.HDiv ka K) (_ : (∀ i, Off S (a i)) ∧ hd a n = e), (∏ᶠ (V) (_ : V ∉ S), c V fun i => a i V) = coeff S A e := fun e => by
    by_cases he : 0 ≤ e
    · lift e to ℕ using he; exact eu e
    · rw [coeff, ite_eq_right he]
      refine finsum_eq_zero_of_forall_eq_zero fun a => finsum_eq_if.trans (ite_eq_right fun h => he ?_)
      rw [← h.2, hd_eq_sum_deg]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun V _ => mul_nonneg ((h.1 i).1 V) (Nat.cast_nonneg _)
  have hs : ∀ μ : Fin n → ℤ, ∀ V ∉ S, ∀ i, sg x μ i V = 0 := fun μ V hV i => Finsupp.single_eq_of_ne fun e => hV (e ▸ hx)
  let Q : ℕ × (Fin n → ℤ) × (Fin n → PadicSections.B.HDiv ka K) → Prop := fun p => (0 ≤ p.2.1 ∧ ∑ i, p.2.1 i = p.1) ∧ (∀ i, Off S (p.2.2 i)) ∧ hd p.2.2 n = d - p.1 * x.deg
  let e : ℕ × (Fin n → ℤ) × (Fin n → PadicSections.B.HDiv ka K) → _ := fun p => p.2.2 + sg x p.2.1
  have bij : Set.BijOn e ({p | Q p} ∩ Function.support fun p => Φ (e p)) ({a | hd a n = d} ∩ Function.support Φ) := by
    refine ⟨fun p hp => ⟨?_, hp.2⟩, ?_, ?_⟩
    · show hd (_ + _) n = d
      rw [partial_divisor_sum_add, hd_sg_eq_sum_mul_deg, hp.1.2.2, hp.1.1.2]; ring
    · rintro ⟨m, μ, a⟩ hp ⟨m', μ', a'⟩ hp' (h : a + sg x μ = a' + sg x μ')
      have : μ = μ' := funext fun i => by
        have := congrArg (fun b => b i x) h
        have z1 : a i x = 0 := (hp.1.2.1 i).2 x hx
        have z2 : a' i x = 0 := (hp'.1.2.1 i).2 x hx
        simpa [sg, z1, z2] using this
      subst this
      have m1 : m = m' := by exact_mod_cast hp.1.1.2.symm.trans hp'.1.1.2
      rw [m1, add_right_cancel h]
    · rintro a ⟨(ha : hd a n = d), (h0 : Φ a ≠ 0)⟩
      have z : ∀ V ∈ S, ∀ i, (a - sg x fun i => a i x) i V = 0 := fun V hV i => by
        by_cases e : x = V
        · simp [sg, e]
        · simp [sg, e, h2 a h0 V hV (Ne.symm e)]
      have pr := eul_prod S Φ c c0 h1 _ (hs fun i => a i x) _ z
      rw [sub_add_cancel] at pr
      have p1 := h3 _ (right_ne_zero_of_mul (pr ▸ h0))
      have p2 : 0 ≤ ∑ i, a i x := Finset.sum_nonneg fun i _ => p1 i
      have p3 := partial_divisor_sum_add (a - sg x fun i => a i x) (sg x fun i => a i x)
      rw [sub_add_cancel, hd_sg_eq_sum_mul_deg, ha] at p3
      have ee : e ((∑ i, a i x).toNat, fun i => a i x, a - sg x fun i => a i x) = a := sub_add_cancel _ _
      refine ⟨_, ⟨⟨⟨p1, (Int.toNat_of_nonneg p2).symm⟩, fun i => ⟨fun V => ?_, fun V hV => z V hV i⟩, ?_⟩, ?_⟩, ee⟩
      · by_cases hV : V ∈ S
        · exact (z V hV i).ge
        · have := h1 V hV (a - sg V fun i => a i V) (fun i => a i V) (fun i => by simp [sg])
          rw [sub_add_cancel] at this
          have := c1 V hV _ (left_ne_zero_of_mul (this ▸ h0)) i
          simpa [hs _ V hV i] using this
      · dsimp only; rw [Int.toNat_of_nonneg p2, p3]; ring
      · rw [Function.mem_support, ee]; exact h0
  have s1 : ∑ᶠ (a) (_ : hd a n = d), Φ a = ∑ᶠ p, ∑ᶠ (_ : Q p), Φ (e p) := by
    have := finsum_mem_eq_of_bijOn (f := fun p => Φ (e p)) (g := Φ) e bij fun _ _ => rfl
    rw [finsum_mem_inter_support, finsum_mem_inter_support] at this
    exact this.symm
  rw [s1, finsum_curry₃]
  · refine finsum_congr fun m => ?_
    rw [← eu', mul_finsum]
    refine finsum_congr fun μ => ?_
    rw [finsum_mul]
    refine finsum_congr fun a => ?_
    simp only [Q, e, finsum_eq_if]
    by_cases q1 : 0 ≤ μ ∧ ∑ i, μ i = m
    · by_cases q2 : (∀ i, Off S (a i)) ∧ hd a n = d - m * x.deg
      · rw [ite_eq_left ⟨q1, q2⟩, ite_eq_left q1, ite_eq_left q2, eul_prod S Φ c c0 h1 _ (hs μ) _ fun V hV i => (q2.1 i).2 V hV]
      · rw [ite_eq_right fun h => q2 h.2, ite_eq_right q2, zero_mul]
    · rw [ite_eq_right fun h => q1 h.1, ite_eq_right q1, mul_zero]
  · refine (Set.Finite.of_injOn bij.1 bij.2.1 hf).subset fun p hp => ?_
    rw [Function.mem_support, finsum_eq_if] at hp
    by_cases q : Q p
    · exact ⟨q, by rwa [ite_eq_left q] at hp⟩
    · exact (hp (ite_eq_right q)).elim

variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om}
theorem series_side (e2 : EulerProductRankinSelbergExpansion) (hF : F.IsAdmissibleAdditiveCharacterFrame) {x} (hx : x ∉ F.T) {a₀ : Fin (k + 1) → B.HDiv ka K} {κ} (hκ : Kap F (tp F.pi a₀) κ)
    (J : (Fin (k + 1) → B.HDiv ka K) ≃+ (Fin (k + 1) → B.HDiv ka K)) (j : (Fin (k + 1) → ℤ) → Fin (k + 1) → ℤ) (j1 : ∀ V μ, J (sg V μ) = sg V (j μ))
    (j2 : ∀ a V, (∀ i, J a i V = 0) ↔ ∀ i, a i V = 0) (j3 : ∀ μ, dl (j μ) = dl μ) (d e : ℤ) (j4 : ∀ a, hd (a₀ + J a) (k + 1) = d ↔ hd a (k + 1) = e)
    {w A : Sat ka K Om} {s : P ka K → (Fin (k + 2) → ℤ) → Om} {s' : P ka K → (Fin (k + 1) → ℤ) → Om} (hs : ∀ V ∉ F.T, (w V).card = k + 2 ∧ 0 ∉ w V ∧ SymmetricFunctionAlgebra.IsSch (w V) (s V)) (hs' : ∀ V ∉ insert x F.T, (A V).card = k + 1 ∧ 0 ∉ A V ∧ SymmetricFunctionAlgebra.IsSch (A V) (s' V))
    {Ω W : Fam ka K (k + 1) → Om}
    (hΩ : ∀ V ∉ F.T, ∀ g μ, IsAdelicFamily g → g V = tp F.pi a₀ V → Ω (g * Pi.mulSingle V (Lo.pw (F.pi V) (j μ))) = (F.sq ^ V.deg) ^ (-(dl μ + ∑ i, μ i)) * s V (Fin.snoc μ 0) * Ω g)
    (hW : ∀ V ∉ insert x F.T, ∀ g μ, IsAdelicFamily g → g V = tp F.pi a₀ V → W (g * Pi.mulSingle V (Lo.pw (F.pi V) (j μ))) = (F.sq ^ V.deg) ^ (-dl μ) * s' V μ * W g)
    (G : (Fin (k + 1) → PadicSections.B.HDiv ka K) → Om) (hG : ∀ a, hd a (k + 1) = d → G a = κ (tp F.pi a) * Ω (tp F.pi a) * W (tp F.pi a)) (hf : {a | hd a (k + 1) = d ∧ G a ≠ 0}.Finite) :
    F.sq ^ e * ∑ᶠ (a) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * G a = (Nat.card ka : Om) ^ de a₀ * κ (tp F.pi a₀) * Ω (tp F.pi a₀) * ∑ᶠ m : ℕ, coeff (insert x F.T) (w.mul A) (e - m * x.deg) *
      ∑ᶠ (μ : Fin (k + 1) → ℤ) (_ : 0 ≤ μ ∧ ∑ i, μ i = m), s x (Fin.snoc μ 0) * (F.sq ^ x.deg) ^ dl μ * W (tp F.pi a₀ * Pi.mulSingle x (Lo.pw (F.pi x) (j μ))) := by
  have s0 := sq_ne hF
  let Φ : (Fin (k + 1) → PadicSections.B.HDiv ka K) → Om := fun a => F.sq ^ hd a (k + 1) * ((Nat.card ka : Om) ^ de (a₀ + J a) *
    (κ (tp F.pi (a₀ + J a)) * Ω (tp F.pi (a₀ + J a)) * W (tp F.pi (a₀ + J a))))
  have hV0 : ∀ (a : Fin (k + 1) → PadicSections.B.HDiv ka K) V, (∀ i, a i V = 0) → tp F.pi (a₀ + J a) V = tp F.pi a₀ V := fun a V h => by
    simp [tp, (j2 a V).2 h]
  have st : ∀ V ∉ F.T, ∀ a μ, (∀ i, a i V = 0) → Φ (a + sg V μ) = F.sq ^ hd a (k + 1) * (Nat.card ka : Om) ^ de (a₀ + J a) * κ (tp F.pi (a₀ + J a)) * Ω (tp F.pi (a₀ + J a)) *
      (s V (Fin.snoc μ 0) * (F.sq ^ V.deg) ^ dl μ * W (tp F.pi (a₀ + J a) * Pi.mulSingle V (Lo.pw (F.pi V) (j μ)))) := fun V hV a μ h => by
    have r0 : F.sq ^ V.deg ≠ 0 := pow_ne_zero _ s0
    have p1 : ∀ m : ℤ, F.sq ^ (m * V.deg) = (F.sq ^ V.deg) ^ m := fun m => by rw [mul_comm, _root_.zpow_mul, zpow_natCast]
    have kk : κ (tp F.pi (a₀ + J a) * Pi.mulSingle V (Lo.pw (F.pi V) (j μ))) = κ (tp F.pi (a₀ + J a)) := kap_congr hκ fun z hz => by
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : z = V => hV (e ▸ hz)), mul_one]
    simp only [Φ, map_add, j1, ← add_assoc, partial_divisor_sum_add]
    rw [torus_family_add, tp_sg_eq_mulSingle, divisorTuple_degree_add (_ + _), de_sg_eq_dl_mul_deg, hd_sg_eq_sum_mul_deg, j3, kk, hΩ V hV _ _ (isAdelicFamily_tp_of_units _ _) (hV0 a V h), ← hF.2.2.2.2.2.2.2.1, zpow_add₀ s0, zpow_add₀ (pow_ne_zero _ s0),
      p1, sq, mul_zpow, mul_zpow, p1, _root_.zpow_neg, zpow_add₀ r0]
    field_simp
  have z0 : hd (0 : Fin (k + 1) → PadicSections.B.HDiv ka K) (k + 1) = 0 := by simp [hd_eq_sum_deg, PadicSections.B.HDiv.deg]
  have sx := fun μ => st x hx 0 μ fun _ => rfl
  simp only [zero_add, map_zero, add_zero, z0, zpow_zero, one_mul] at sx
  have nT : ∀ V ∉ insert x F.T, V ∉ F.T := fun V hV h => hV (Finset.mem_insert_of_mem h)
  let E := J.toEquiv.trans (Equiv.addLeft a₀)
  have := series_euler (insert x F.T) x (Finset.mem_insert_self _ _) Φ (fun V μ => s V (Fin.snoc μ 0) * s' V μ)
    (fun V hV => by
      have : (Fin.snoc (0 : Fin (k + 1) → ℤ) 0 : Fin (k + 2) → ℤ) = 0 := by funext i; induction i using Fin.lastCases <;> simp
      rw [this, (hs V (nT V hV)).2.2.1, (hs' V hV).2.2.1, one_mul])
    (fun V hV μ h => snoc_pos (hs V (nT V hV)).2.2 (left_ne_zero_of_mul h))
    (fun V hV a μ h => by
      have r0 : F.sq ^ V.deg ≠ 0 := pow_ne_zero _ s0
      rw [st V (nT V hV) a μ h, hW V hV _ _ (isAdelicFamily_tp_of_units _ _) (hV0 a V h), _root_.zpow_neg]
      simp only [Φ]; field_simp)
    (fun a h z hz hzx => (j2 a z).1 fun i => by
      have := torusExponent_eq_of_kernel_ne_zero hF hκ (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h)))) ((Finset.mem_insert.1 hz).resolve_left hzx) i
      simpa using this)
    (fun μ h => snoc_pos (hs x hx).2.2 (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul (sx μ ▸ h))))) e
    ((hf.preimage E.injective.injOn).subset fun a ha => ⟨(j4 a).2 ha.1, by
      change G (a₀ + J a) ≠ 0
      rw [hG _ ((j4 a).2 ha.1)]; exact right_ne_zero_of_mul (right_ne_zero_of_mul ha.2)⟩) (w.mul A)
    (fun m => by
      rw [coeff, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast, ← e2 ka K Om _ _ _ _ (k + 1) hF.1 1 _ w A s s' m fun V hV =>
        ⟨(hs V (nT V hV)).1, (hs' V hV).1, (hs V (nT V hV)).2.1, (hs' V hV).2.1, (hs V (nT V hV)).2.2, (hs' V hV).2.2⟩]
      simp only [Fin.append_right_eq_snoc, Pi.zero_apply])
  rw [← finsum_comp_equiv E, mul_finsum, mul_finsum]
  refine Eq.trans (finsum_congr fun a => ?_) (this.trans (finsum_congr fun m => ?_))
  · change _ * ∑ᶠ (_ : hd (a₀ + J a) (k + 1) = d), _ ^ de (a₀ + J a) * G (a₀ + J a) = _
    simp only [finsum_eq_if, j4]
    split_ifs with h
    · rw [hG _ ((j4 a).2 h), ← h]
    · simp
  · rw [mul_left_comm, mul_finsum _ (_ * Ω _)]
    congr 2; funext μ
    simp only [finsum_eq_if, sx]; split_ifs <;> simp

open Lean in
run_cmd do
  for name in [``series_euler, ``series_side] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
