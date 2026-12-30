/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:01:05 +08:00
-/
import integrations.gln.CurveTransfer
import AnabelianGeometry.Foundations.GaloisRepresentations.Chebotarev.Main02
import AnabelianGeometry.Foundations.GaloisRepresentations.FiniteDeterminantTwist.Degree
import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement

/-! # Moving constant twists to a new prime

A restriction to a vertical curve may be reducible, and its summands
may have infinite determinant. We need to carry the constant twists
in gln's K0 decomposition to a new coefficient field. Their new sizes
are controlled by the roots at a single unramified point.

The action on constants and the roots in the K0 decomposition follow
AnabelianGeometry/Foundations/GaloisRepresentations/FunctionFieldBaseChange/CommonElement.lean
and AnabelianGeometry/Foundations/FundamentalGroups/TowerInstance/AutomorphismDegree.lean
of constantterm/gln (Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands CommonElement

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

theorem inert_constants [Finite ka] {v : P ka K} {g : GK K}
    (hg : g ∈ (places ka K).inertia v) : ActsAsPowerOnRootsOfUnity 1 g := by
  obtain ⟨w,_,hw⟩ := hg
  obtain ⟨q,hq⟩ := CharP.exists ka
  have := Fact.mk (CharP.char_is_prime ka q)
  have : CharP K q := charP_of_injective_algebraMap (algebraMap ka K).injective q
  have : CharP (Cl K) q := charP_of_injective_algebraMap (algebraMap K _).injective q
  intro x hx
  obtain ⟨M,a,b⟩ := per q 1 hx
  rw [pow_one] at b ⊢
  have h : (g x - x) ^ (q ^ M) = g x - x := by rw [sub_pow_char_pow, ← map_pow, b]
  exact sub_eq_zero.mp (AutomorphismDegreeMod.eq_of_val_lt q a h w
    (hw.2 x (AutomorphismDegreeMod.mem_u q a b w).1))

/-- The character is trivial on all inertia and takes the prescribed
values at geometric Frobenius elements. -/
theorem constant_twist [Finite ka] (hK : B.IsFunField ka K) (v : P ka K)
    {a : PadicAlgCl ℓ} (ha : ‖a‖ = 1) :
    ∃ χ : GK K →* (PadicAlgCl ℓ)ˣ, (Continuous fun g => (χ g).val) ∧
      (∀ w, (places ka K).Unramified χ w) ∧
      ∀ (g : GK K) (n : ℕ), ActsAsPowerOnRootsOfUnity (Nat.card ka ^ n) g →
        (χ g⁻¹).val = a ^ n := by
  obtain ⟨C,h⟩ := hCh_holds ka K {v.1} hK (Set.finite_singleton _) ⟨_,rfl,v.2.2⟩
  have := Fact.mk h.1
  obtain ⟨χ,c,_,e⟩ := exists_character_inv_eq_pow_degree h a ha
  have val : ∀ (g : GK K) (n : ℕ), ActsAsPowerOnRootsOfUnity (Nat.card ka ^ n) g →
      (χ g⁻¹).val = a ^ n := by
    intro g n hg
    apply e
    apply dg_of_forall_isOfFinOrder_eq_pow h.1
    rwa [← h.2.1]
  refine ⟨χ,c,?_,val⟩
  intro w g hg
  have eq := val g 0 (by rw [pow_zero]; exact inert_constants hg)
  rw [pow_zero] at eq
  have eq' : χ g⁻¹ = 1 := Units.ext eq
  rwa [map_inv,inv_eq_one] at eq'

private theorem prod_unit {L : Type} [NormedField L] (e : PadicAlgCl p →+* L) {s : Multiset (PadicAlgCl p)}
    (h : ∀ x ∈ s, ‖e x‖ = 1) : ‖e s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.prod_cons,map_mul,norm_mul,h _ (Multiset.mem_cons_self _ _),
      ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)),one_mul]

variable [Finite ka] {d : ℕ}

omit [Finite ka] in
private theorem scalar_unit {L : Type} [NormedField L] (e : PadicAlgCl p →+* L)
    {τ : Gal K p d} (h : τ.IsIrreducibleFiniteOrderDet ka) {g : GK K}
    {a : PadicAlgCl p} {n : ℕ} (hn : 0 < n)
    (u : ∀ x ∈ (τ.ρ g).val.charpoly.roots.map (a ^ n * ·), ‖e x‖ = 1) :
    ‖e a‖ = 1 := by
  have o := prod_unit e u
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
    ← Matrix.det_eq_prod_roots_charpoly, IsAlgClosed.card_roots_eq_natDegree,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at o
  obtain ⟨k,hk,hdet⟩ := h.2.2.2.exists_pow_eq_one
  have dt : (τ.ρ g).val.det ^ k = 1 := congrArg Units.val (DFunLike.congr_fun hdet g)
  have unit := (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k,hk,show e (τ.ρ g).val.det ^ k = 1 by rw [← map_pow,dt,map_one]⟩).norm_eq_one
  rw [map_mul,norm_mul,unit,mul_one,map_pow,map_pow,norm_pow,norm_pow,
    pow_eq_one_iff_of_nonneg (by positivity) (Nat.ne_of_gt h.1),
    pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at o
  exact o

/-- The full list of summands with the unit condition at the target
prime, obtained from any one positive-degree element. -/
theorem decompose {L : Type} [NormedField L] (k0 : K0) (hK : B.IsFunField ka K) (hp : (p : ka) ≠ 0)
    (e : PadicAlgCl p →+* L)
    (σ : Gal K p d) (f : (σ.Ram ka).Finite)
    {g : GK K} {n : ℕ} (hn : 0 < n) (act : ActsAsPowerOnRootsOfUnity (Nat.card ka ^ n) g)
    (u : ∀ x ∈ (σ.ρ g⁻¹).val.charpoly.roots, ‖e x‖ = 1) :
    ∃ (N : ℕ) (r : Fin N → ℕ) (τ : (i : Fin N) → Gal K p (r i)) (a : Fin N → PadicAlgCl p),
      d = ∑ i, r i ∧
      (∀ i, (τ i).IsIrreducibleFiniteOrderDet ka ∧ ‖e (a i)‖ = 1 ∧
        ∀ v : P ka K, σ.Unr v → (τ i).Unr v) ∧
      ∀ (x : GK K) (m : ℕ), ActsAsPowerOnRootsOfUnity (Nat.card ka ^ m) x →
        (σ.ρ x⁻¹).val.charpoly.roots =
          ∑ i, ((τ i).ρ x⁻¹).val.charpoly.roots.map (a i ^ m * ·) := by
  obtain ⟨sq,hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : PadicAlgCl p) two_pos
  obtain ⟨N,r,τ,a,s,t⟩ := (k0 ka K p sq d hK hp hsq σ).2.2 f
  have nz : ∀ i, a i ≠ 0 := fun i h => by simpa [h] using (s i).2.1
  have c : ∀ (x : GK K) (m : ℕ), ActsAsPowerOnRootsOfUnity (Nat.card ka ^ m) x →
      (σ.ρ x⁻¹).val.charpoly.roots =
        ∑ i, ((τ i).ρ x⁻¹).val.charpoly.roots.map (a i ^ m * ·) := by
    intro x m h
    rw [t x m h,Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ => (Matrix.charpoly_monic _).ne_zero)]
    simp only [roots_charpoly_smul_eq_map _ (pow_ne_zero m (nz _))]
    rfl
  refine ⟨N,r,τ,a,?_,fun i => ⟨(s i).1,?_,(s i).2.2⟩,c⟩
  · have dim := congrArg Multiset.card (c g n act)
    simpa only [Multiset.card_sum,Multiset.card_map,IsAlgClosed.card_roots_eq_natDegree,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using dim
  rw [c g n act] at u
  exact scalar_unit e (s i).1 (g := g⁻¹) hn fun x hx =>
    u x (Multiset.mem_sum.mpr ⟨i,Finset.mem_univ _,hx⟩)

end CatLib.Frobenius.Gln
