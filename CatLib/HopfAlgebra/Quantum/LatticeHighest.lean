/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:43:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LatticeDatum
public import CatLib.HopfAlgebra.FDRepDensity
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Highest lines in representations with an extended torus

An orbit of a highest vector is spanned by its lowering words. If a
torus element pairs to one with every simple root, its eigenvalue on
the original line separates that line from all nonempty lowering words.
Applied to a pair of highest vectors, this proves uniqueness of an
irreducible representation of a prescribed highest weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.LatticeDatum
open CategoryTheory Hopf Module.End
set_option backward.isDefEq.respectTransparency false

variable {k ι Λ V : Type*} [Field k] [AddCommGroup Λ] {D : Datum k ι}
    (L : LatticeDatum D Λ) [AddCommGroup V] [Module k V]
    (R : L.AlgebraOf →ₐ[k] Module.End k V) (v : V)

/-- A highest line is stable under the torus and killed by the raising operators. -/
structure HighestLine : Prop where
  torus : ∀ μ, ∃ c : k, R (L.toral μ) v = c • v
  raise : ∀ i, R (L.ofRoot (E D i)) v = 0

/-- Lower a vector along a word in the simple roots. -/
def lowered : List ι → V
  | [] => v
  | i :: w => R (L.ofRoot (F D i)) (lowered w)

abbrev lowerSpan : Submodule k V := Submodule.span k (Set.range (L.lowered R v))

variable {L R v}

theorem lowered_mem (w : List ι) : L.lowered R v w ∈ L.lowerSpan R v :=
  Submodule.subset_span ⟨w, rfl⟩

theorem lower_mem {x : V} (hx : x ∈ L.lowerSpan R v) (i : ι) :
    R (L.ofRoot (F D i)) x ∈ L.lowerSpan R v := by
  induction hx using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨w, rfl⟩ := hw
    exact lowered_mem (i :: w)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

theorem toral_lower (μ : Λ) (i : ι) {x : V} {c : k} (h : R (L.toral μ) x = c • x) :
    R (L.toral μ) (R (L.ofRoot (F D i)) x) =
      ((weight D.q (L.pairing i μ))⁻¹ * c) • R (L.ofRoot (F D i)) x := by
  rw [← Module.End.mul_apply, ← map_mul, toral_mul_F, map_smul, map_mul,
    LinearMap.smul_apply, Module.End.mul_apply, h, map_smul, smul_smul]

namespace HighestLine
variable (h : L.HighestLine R v)
include h

theorem toral_word (w : List ι) (μ : Λ) :
    ∃ c : k, R (L.toral μ) (L.lowered R v w) = c • L.lowered R v w := by
  induction w with
  | nil => exact h.torus μ
  | cons i w ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨_, toral_lower μ i hc⟩

theorem torus_mem (w : List ι) (μ : Λ) :
    R (L.toral μ) (L.lowered R v w) ∈ L.lowerSpan R v := by
  obtain ⟨c, hc⟩ := h.toral_word w μ
  rw [hc]
  exact Submodule.smul_mem _ c (lowered_mem w)

theorem raise_mem (i : ι) (w : List ι) :
    R (L.ofRoot (E D i)) (L.lowered R v w) ∈ L.lowerSpan R v := by
  induction w with
  | nil =>
    rw [lowered, h.raise]
    exact zero_mem _
  | cons j w ih =>
    rw [lowered, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    rcases eq_or_ne i j with rfl | hij
    · rw [sub_eq_iff_eq_add.mp (commutator D i), map_add, map_smul, map_sub,
        ofRoot_K, ofRoot_Kinv, map_mul, map_add, map_smul, map_sub, map_mul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply]
      exact add_mem (Submodule.smul_mem _ _ (sub_mem (h.torus_mem w _) (h.torus_mem w _)))
        (lower_mem ih _)
    · rw [E_mul_F D hij, map_mul, map_mul, Module.End.mul_apply]
      exact lower_mem ih _

theorem stable (a : L.AlgebraOf) {x : V} (hx : x ∈ L.lowerSpan R v) :
    R a x ∈ L.lowerSpan R v := by
  induction a using L.induction_on generalizing x with
  | scalar r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ r hx
  | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha hx) (hb hx)
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply]; exact ha (hb hx)
  | neg i => exact lower_mem hx i
  | pos i | torus i =>
    induction hx using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨w, rfl⟩ := hw
      first | exact h.raise_mem i w | exact h.torus_mem w i
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ he hg => rw [map_add]; exact add_mem he hg
    | smul c _ _ he => rw [map_smul]; exact Submodule.smul_mem _ c he

theorem top_line (τ : Λ) (ht : ∀ i, L.pairing i τ = 1)
    (hroot : ∀ d : ℕ, 0 < d → (D.q : k) ^ d ≠ 1) (hv : v ≠ 0)
    {c : k} (hc : R (L.toral τ) v = c • v) (a : L.AlgebraOf)
    (ha : R (L.toral τ) (R a v) = c • R a v) : ∃ r : k, R a v = r • v := by
  have hcn : c ≠ 0 := by
    intro e
    rw [e, zero_smul] at hc
    apply hv
    calc
      _ = R (L.toral (-τ)) (R (L.toral τ) v) := by
        rw [← Module.End.mul_apply, ← map_mul, ← toral_add, neg_add_cancel,
          toral_zero, map_one, Module.End.one_apply]
      _ = 0 := by rw [hc, map_zero]
  have hword (w : List ι) : R (L.toral τ) (L.lowered R v w) =
      (((D.q : k) ^ w.length)⁻¹ * c) • L.lowered R v w := by
    induction w with
    | nil => simpa [lowered] using hc
    | cons i w ih =>
      rw [lowered, toral_lower τ i ih, ht, List.length_cons, pow_succ, mul_inv_rev, mul_assoc]
      simp [weight]
  let W := ⨆ d ∈ {d : k | d ≠ c}, eigenspace (R (L.toral τ)) d
  have hle : L.lowerSpan R v ≤ Submodule.span k {v} ⊔ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    cases w with
    | nil => exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton v))
    | cons i w =>
      apply Submodule.mem_sup_right
      refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
        (show (((D.q : k) ^ (i :: w).length)⁻¹ * c) ∈ {d : k | d ≠ c} from ?_)
        (mem_eigenspace_iff.mpr (hword (i :: w))))
      intro he
      exact hroot _ (by simp) (inv_eq_one.mp (mul_right_cancel₀ hcn (he.trans (one_mul c).symm)))
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (hle (h.stable a (show v ∈ L.lowerSpan R v from lowered_mem [])))
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hye : y ∈ eigenspace (R (L.toral τ)) c := by
    rw [eq_sub_of_add_eq' hxy]
    exact sub_mem (mem_eigenspace_iff.mpr ha) (Submodule.smul_mem _ r (mem_eigenspace_iff.mpr hc))
  have hd : Disjoint (eigenspace (R (L.toral τ)) c) W :=
    (eigenspaces_iSupIndep _).disjoint_biSup (show c ∉ {d : k | d ≠ c} from fun e => e rfl)
  rw [Submodule.disjoint_def.mp hd _ hye hy, add_zero] at hxy
  exact ⟨r, hxy.symm⟩

end HighestLine

section Uniqueness

variable {M N : FDRep k L.AlgebraOf} {x : M.V} {y : N.V}

private def orbit (M : FDRep k L.AlgebraOf) (x : M.V) : L.AlgebraOf →ₗ[k] M.V :=
  (LinearMap.applyₗ x).comp M.ρ.toLinearMap

private theorem orbit_surjective (h : IsIrreducibleRep M.ρ) (hx : x ≠ 0) :
    Function.Surjective (orbit M x) := by
  apply LinearMap.range_eq_top.mp
  refine (h.2 (LinearMap.range (orbit M x)) ?_).resolve_left ?_
  · rintro a _ ⟨b, rfl⟩
    exact ⟨a * b, by change M.ρ (a * b) x = M.ρ a (M.ρ b x); rw [map_mul, Module.End.mul_apply]⟩
  · intro he
    have hmem : x ∈ LinearMap.range (orbit M x) :=
      ⟨1, by change M.ρ 1 x = x; rw [map_one, Module.End.one_apply]⟩
    rw [he, Submodule.mem_bot] at hmem
    exact hx hmem

/-- The joint highest line forces every annihilator of the first generator to
annihilate the second. Otherwise one could reach (0, y) inside that line. -/
private theorem orbit_ker_le (τ : Λ) (ht : ∀ i, L.pairing i τ = 1)
    (hroot : ∀ d : ℕ, 0 < d → (D.q : k) ^ d ≠ 1)
    (hN : IsIrreducibleRep N.ρ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : L.HighestLine (prodRep M.ρ N.ρ) (x, y)) :
    LinearMap.ker (orbit M x) ≤ LinearMap.ker (orbit N y) := by
  intro a ha
  change M.ρ a x = 0 at ha
  change N.ρ a y = 0
  by_contra hn
  obtain ⟨b, hb⟩ := orbit_surjective hN hn y
  change N.ρ b (N.ρ a y) = y at hb
  have he : prodRep M.ρ N.ρ (b * a) (x, y) = (0, y) := by
    change (M.ρ (b * a) x, N.ρ (b * a) y) = _
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, map_zero, hb]
  obtain ⟨c, hc⟩ := h.torus τ
  have hxy : (x, y) ≠ 0 := fun e => hx (congrArg Prod.fst e)
  obtain ⟨r, hr⟩ := h.top_line τ ht hroot hxy hc (b * a) (by
    rw [he]
    change (M.ρ _ 0, N.ρ _ y) = _
    rw [map_zero]
    have hc₂ := congrArg Prod.snd hc
    exact Prod.ext (smul_zero c).symm hc₂)
  rw [he] at hr
  have hz : r = 0 := (smul_eq_zero.mp
    (show r • x = 0 from congrArg Prod.fst hr.symm)).resolve_right hx
  rw [hz, zero_smul] at hr
  exact hy (congrArg Prod.snd hr)

/-- Two irreducible modules with simultaneous highest vectors of the
same toral character are isomorphic. -/
theorem nonempty_iso_of_highest (τ : Λ) (ht : ∀ i, L.pairing i τ = 1)
    (hroot : ∀ d : ℕ, 0 < d → (D.q : k) ^ d ≠ 1)
    (hM : IsIrreducibleRep M.ρ) (hN : IsIrreducibleRep N.ρ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : L.HighestLine (prodRep M.ρ N.ρ) (x, y)) :
    Nonempty (M ≅ N) := by
  have h' : L.HighestLine (prodRep N.ρ M.ρ) (y, x) := by
    constructor
    · intro μ
      obtain ⟨c, hc⟩ := h.torus μ
      exact ⟨c, congrArg Prod.swap hc⟩
    · exact fun i => congrArg Prod.swap (h.raise i)
  have hm := orbit_surjective hM hx
  have hn := orbit_surjective hN hy
  have le := orbit_ker_le τ ht hroot hN hx hy h
  have ge := orbit_ker_le τ ht hroot hM hy hx h'
  let f := LinearMap.liftOfSurjective hm ⟨orbit N y, le⟩
  have hf (a : L.AlgebraOf) : f (M.ρ a x) = N.ρ a y :=
    LinearMap.equivOfSurjective_apply hm le (m := a)
  have bij : Function.Bijective f := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro z hz
      obtain ⟨a, rfl⟩ := hm z
      change f (M.ρ a x) = 0 at hz
      rw [hf] at hz
      rw [Submodule.mem_bot]
      exact ge (show a ∈ LinearMap.ker (orbit N y) from hz)
    · intro z
      obtain ⟨a, rfl⟩ := hn z
      exact ⟨_, hf a⟩
  refine ⟨FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f bij) (fun a => ?_)⟩
  refine LinearMap.ext fun z => ?_
  obtain ⟨b, rfl⟩ := hm z
  change f (M.ρ a (M.ρ b x)) = N.ρ a (f (M.ρ b x))
  rw [← Module.End.mul_apply, ← map_mul, hf, hf, map_mul, Module.End.mul_apply]

end Uniqueness

end CatLib.QuantumGroup.LatticeDatum
