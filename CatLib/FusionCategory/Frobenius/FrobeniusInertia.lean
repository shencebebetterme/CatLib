/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:30:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteNormalization

/-! # Eliminating point inertia by integral Frobenius expansions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

theorem fixed_of_expansion {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Fact p.Prime] [CharP R p] [Fintype J] {u : J → R}
    (expand : ∀ x : R, Expanded p u x) (g : R ≃+* R) (fix : ∀ j, g (u j) = u j)
    (ψ : R →+* E) (atPt : ∀ x, ψ x = ψ (g x)) (x : R) : g x = x := by
  let I := Ideal.span (Set.range fun a => g a - a)
  have le : I ≤ RingHom.ker ψ := Ideal.span_le.mpr (by
    rintro _ ⟨a,rfl⟩
    change ψ (g a - a) = 0
    rw [map_sub,← atPt,sub_self])
  have m (a) : g a - a ∈ I := Ideal.subset_span (Set.mem_range_self a)
  have sub : I ≤ I • I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change g a - a ∈ I • I
    obtain ⟨b,rfl⟩ := expand a
    rw [map_sum,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    have h : g (digit u i) = digit u i := by simp [digit,mon,map_prod,fix]
    rw [map_mul,h,map_pow,← mul_sub,← sub_pow_char]
    apply Ideal.mul_mem_left
    have pos := (Fact.out : p.Prime).two_le
    rw [show p = p-1+1 by omega,pow_succ]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_of_mem I (m (b i)) _ (by omega)) (m _)
  obtain ⟨r,e,t⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I I (IsNoetherian.noetherian _) sub
  have h := RingHom.mem_ker.mp (le e)
  rw [map_sub,map_one,sub_eq_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (t _ (m x))).resolve_left
    (fun h' => zero_ne_one ((map_zero ψ).symm.trans ((congrArg ψ h'.symm).trans h))))

open IntermediateField

variable [Fintype J] [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [Algebra (adjoin k (range z)) L] [IsScalarTower (adjoin k (range z)) L K]
    [FiniteDimensional (adjoin k (range z)) L] [IsGalois (adjoin k (range z)) L] {b : MvPolynomial J k}

theorem Splits.noInertia (s : Splits p z D L) (h : Parameters (algebraMap k K) z D b) :
    NoInertia (adjoin k (range z)) L D := by
  let F := adjoin k (range z)
  let R := normRing D L
  have : IsNoetherianRing R := noetherian h.normal
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    apply Subtype.ext
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k _).injective p
    exact CharP.cast_eq_zero K p)
  have base : D ≤ L.toSubring := h.normal.le.trans
    (show F.toSubring ≤ L.toSubring from layer_sub)
  let u : J → R := fun j => ⟨z j,norm_base base (h.le (poly_coord _ _ j))⟩
  have expand (w : R) : Expanded p u w := by
    obtain ⟨a,ma,e⟩ := expansion (z := z) (L := L) (p := p) w.val w.2.1
    have mem := s.expanded (Fact.out : p.Prime).pos ma (e ▸ w.2)
    refine ⟨fun i => ⟨a i,mem i⟩,?_⟩
    apply Subtype.ext
    change w.val = R.subtype _
    rw [map_sum]
    simp only [map_mul,digit_map,map_pow]
    exact e
  intro E _ ψ g eq x mx
  let t := chart_stable (L := L) h.normal.le
  have fix (j) : t.action g (u j) = u j :=
    Subtype.ext (fixes (F := F) (subset_adjoin _ _ (mem_range_self j)) g)
  have fixed (w : R) : g w.val = w.val :=
    congrArg Subtype.val (fixed_of_expansion expand _ fix ψ (fun a => eq a _ rfl) w)
  obtain ⟨d,hd,n,m⟩ := multiply h.normal mx
  have e : g d = d := fixes (h.normal.le hd) g
  have r : g (d*x) = d*x := fixed ⟨_,m⟩
  rw [map_mul,e] at r
  exact mul_left_cancel₀ n r

end Axis

end CatLib.Frobenius.External.Companion.Specialization
