/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:38:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjacentMotion
public import CatLib.FusionCategory.Frobenius.PrimeOrbit

/-! # A scalar two-point twist in prime rank

Outside the finite-line case, one of the two point motions must
act by scalars. This includes pairs containing the outside mark.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover RankOneUpdate
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem finite_line_of_kernel {G Q : Type} [Group G] [Group Q] [Finite Q]
    (ρ : Representation ℂ G V) (q : G →* Q)
    (h : FiniteLineOrbit (ρ.comp q.ker.subtype)) : FiniteLineOrbit ρ := by
  obtain ⟨v,nz,fin⟩ := h
  choose s hs using q.rangeRestrict_surjective
  let P := Submodule.span ℂ {v}
  let L := Set.range fun g : q.ker => P.map (ρ g.val)
  have := (show L.Finite from fin).to_subtype
  refine ⟨v,nz,(Set.finite_range fun p : q.range × L => p.2.val.map (ρ (s p.1))).subset ?_⟩
  rintro _ ⟨g,rfl⟩
  let t := s (q.rangeRestrict g)
  have e : q t = q g := congrArg Subtype.val (hs (q.rangeRestrict g))
  let x : q.ker := ⟨t⁻¹*g,by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]⟩
  refine ⟨⟨q.rangeRestrict g,⟨_,Set.mem_range_self x⟩⟩,?_⟩
  change (P.map (ρ (t⁻¹*g))).map (ρ t) = P.map (ρ g)
  rw [← Submodule.map_comp,← End.mul_eq_comp,← map_mul,mul_inv_cancel_left]

theorem scalar_normal_prime {G : Type} [Group G] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (irr : ρ.IsIrreducible)
    (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ)
    (N : Subgroup G) [N.Normal] {g : G} (hg : g ∈ N) (ns : ¬ Scalar (ρ g))
    (X : End ℂ V) (h : ∀ k ∈ N, Commute (ρ k) X) : Scalar X := by
  let := Module.nontrivial_of_finrank_pos prime.pos
  have := normal_prime ρ irr prime inf N hg ns
  obtain ⟨a,ha⟩ := End.exists_eigenvalue X
  let P : Subrepresentation (ρ.comp N.subtype) := {
    toSubmodule := X.eigenspace a
    apply_mem_toSubmodule := fun k => keeps_eigen (h k.val k.property) a }
  have e : X.eigenspace a = ⊤ := congrArg Subrepresentation.toSubmodule
    ((eq_bot_or_eq_top P).resolve_left (fun e => ha (congrArg Subrepresentation.toSubmodule e)))
  exact ⟨a,LinearMap.ext fun v => End.mem_eigenspace_iff.mp
    (show v ∈ X.eigenspace a by rw [e]; trivial)⟩

namespace Motion

variable {I : Type*} {n : ℕ} {w : Fin n → I} (ρ : Representation ℂ (stabilizer w) V)
local notation "F" => Fin (n+1)
local notation "σ" => ordered ρ
local notation "T" => chord w

def Inactive : Prop :=
  ∃ p q : Fin (n+1), Gap p q ∧ ∀ i, Scalar (ordered ρ (step w p q i))

theorem inactive [FiniteDimensional ℂ V] (irr : (ordered ρ).IsIrreducible)
    (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ)
    {p q r : F} (a : Gap p q) (b : Gap q r) (neq : p ≠ r)
    (scalar : Scalar (σ (T p r))) : Inactive ρ := by
  by_cases left : ∀ k, Scalar (σ (step w p q k))
  · exact ⟨p,q,a,left⟩
  push Not at left
  obtain ⟨k,hk⟩ := left
  have := normal w a
  refine ⟨q,r,b,fun l => scalar_normal_prime (σ) irr prime
    (fun h => inf (finite_line_of_kernel ρ (perm w) h)) _ (member w k) hk _ ?_⟩
  intro g hg
  have cent : Hexagon.Central ((σ).toHomUnits (T p r)) := by
    intro y
    apply Units.ext
    obtain ⟨z,e⟩ := scalar
    exact (show Commute (σ (T p r)) y.val by rw [e]; exact (Commute.one_left _).smul_left _).eq
  exact congrArg Units.val (commute_moving (σ).toHomUnits a b neq cent hg l).eq

theorem gap_next {x y : Fin (n+1)} (e : y.val = x.val + 1) : Gap x y := by
  exact .inl ⟨by omega,fun z => by omega⟩

theorem gap_last {x y : Fin (n+1)} (a : x.val = n) (b : y.val = 0) (hn : 0 < n) :
    Gap x y := by
  exact .inr ⟨by omega,fun z => by omega⟩

theorem inactive_of_short [FiniteDimensional ℂ V] (irr : (ordered ρ).IsIrreducible)
    (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ) (hn : 3 ≤ n)
    {i j : ℕ} (le : j ≤ n) (short : j = i+2 ∨ (i < j ∧ j-i = n-1))
    (scalar : Scalar (ρ (Hexagon.loop w i j))) : Inactive ρ := by
  let x : F := ⟨i,by omega⟩
  let y : F := ⟨j,by omega⟩
  have s : Scalar (σ (T x y)) := by
    change Scalar (ρ (T x y).val)
    rwa [val w (show x ≤ y by exact Fin.le_def.mpr (show i ≤ j by omega))]
  rcases short with h|h
  · let m : F := ⟨i+1,by omega⟩
    exact inactive ρ irr prime inf (q := m) (gap_next rfl) (gap_next (by simp [m,y,h]))
      (by intro e; have := congrArg Fin.val e; dsimp [x,y] at this; omega) s
  rw [swap] at s
  by_cases z : i = 0
  · let m : F := ⟨n,by omega⟩
    exact inactive ρ irr prime inf (q := m) (gap_next (by dsimp [m,y]; omega))
      (gap_last rfl z (by omega)) (by intro e; have := congrArg Fin.val e; dsimp [x,y] at this; omega) s
  let m : F := ⟨0,by omega⟩
  exact inactive ρ irr prime inf (q := m) (gap_last (by dsimp [y]; omega) rfl (by omega))
    (gap_next (by dsimp [x,m]; omega)) (by intro e; have := congrArg Fin.val e; dsimp [x,y] at this; omega) s

end Motion
end CatLib.Frobenius.External
