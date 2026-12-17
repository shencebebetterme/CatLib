/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:27:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VirtualDiagonal
public import CatLib.FusionCategory.Frobenius.CliffordDegree
public import CatLib.FusionCategory.Frobenius.SimplePentagon

/-! # Normal subgroups in prime dimension outside the finite-line case

Clifford divisibility makes every reducible normal restriction diagonal.
The translates of any eigenspace are then coordinate subspaces. Their
finite permutation action produces a finite-index normal subgroup with
a proper invariant subspace, and hence with an invariant line.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module Constituent Boundary RankOneUpdate
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

namespace Diagonal

theorem line_orbit {Q : Type} [Group Q] [Finite Q] (q : G →* Q)
    (v : V) (nz : v ≠ 0) (fixed : ∀ g ∈ q.ker, ∃ c : ℂ, c • v = ρ g v) :
    FiniteLineOrbit ρ := by
  choose s hs using q.rangeRestrict_surjective
  let P := Submodule.span ℂ {v}
  have stable (g : G) (hg : g ∈ q.ker) : P.map (ρ g) = P := by
    obtain ⟨c,hc⟩ := fixed g hg
    have cn : c ≠ 0 := by
      intro z
      have e := congrArg (ρ g⁻¹) hc
      rw [z,zero_smul,map_zero,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at e
      exact nz e.symm
    unfold P
    rw [Submodule.map_span,Set.image_singleton,eq_comm,Submodule.span_singleton_eq_span_singleton]
    exact ⟨Units.mk0 c cn,hc⟩
  refine ⟨v,nz,(Set.finite_range (fun i => P.map (ρ (s i)))).subset ?_⟩
  rintro _ ⟨g,rfl⟩
  let t := s (q.rangeRestrict g)
  have e : q t = q g := congrArg Subtype.val (hs (q.rangeRestrict g))
  have a := stable (t⁻¹*g) (by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel])
  refine ⟨q.rangeRestrict g,?_⟩
  change P.map (ρ t) = P.map (ρ g)
  have z := congrArg (Submodule.map (ρ t)) a
  rw [← Submodule.map_comp,← End.mul_eq_comp,← map_mul,mul_inv_cancel_left] at z
  exact z.symm

variable [FiniteDimensional ℂ V] (irr : ρ.IsIrreducible) (prime : (finrank ℂ V).Prime)
    (N : Subgroup G) [N.Normal]
local notation "σ" => ρ.comp N.subtype

include irr prime in
theorem normal_line (red : ¬ IsSimpleOrder (Subrepresentation (ρ.comp N.subtype))) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ N, ∃ c : ℂ, c • v = ρ g v := by
  let := Module.nontrivial_of_finrank_pos prime.pos
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (σ 1)
  obtain ⟨U,hU,_⟩ := eigenvalue_on_atom (normal_restriction ρ N inferInstance) ha
  have dim := normal_degree ρ N irr U hU
  have line : finrank ℂ U.toSubmodule = 1 := by
    rcases (Nat.dvd_prime prime).mp dim with h|h
    · exact h
    have top : U = ⊤ := by
      apply SetLike.ext
      intro v
      change v ∈ U.toSubmodule ↔ v ∈ (⊤ : Submodule ℂ V)
      rw [Submodule.eq_top_of_finrank_eq h]
    exact (red (isSimpleOrder_iff_isAtom_top.mpr (top ▸ hU))).elim
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr (show finrank ℂ U.toSubmodule ≠ 0 by omega))
  refine ⟨v,nz,fun g hg => ?_⟩
  obtain ⟨c,t⟩ := exists_smul_eq_of_finrank_eq_one line
    (show (⟨v,hv⟩ : U.toSubmodule) ≠ 0 from fun e => nz (congrArg Subtype.val e))
    (U.toRepresentation ⟨g,hg⟩ ⟨v,hv⟩)
  exact ⟨c,congrArg Subtype.val t⟩

theorem coordinate_spaces {ι : Type} (e : Basis ι ℂ V) (a : ℂ) :
    {P : Submodule ℂ V | ∃ A : End ℂ V, Aligned e A ∧ P = A.eigenspace a}.Finite := by
  let := e.linearIndependent.finite
  let T (s : Set ι) := ⨅ i ∈ s, LinearMap.ker (e.coord i)
  apply (Set.finite_range T).subset
  rintro _ ⟨A,hA,rfl⟩
  refine ⟨{i | entry e A i ≠ a},?_⟩
  ext v
  simp only [T,Submodule.mem_iInf,LinearMap.mem_ker,Set.mem_ofPred_eq,End.mem_eigenspace_iff]
  constructor
  · intro h
    apply e.ext_elem_iff.mpr
    intro i
    change e.coord i (A v) = e.coord i (a • v)
    rw [coord e hA,map_smul,smul_eq_mul]
    by_cases eq : entry e A i = a
    · rw [eq]
    rw [h i eq,mul_zero,mul_zero]
  intro h i ne
  have u := coord e hA i v
  rw [h,map_smul,smul_eq_mul] at u
  exact by_contra fun nz => ne (mul_right_cancel₀ nz u.symm)

include irr prime in
theorem orbit_of_subspace (P : Submodule ℂ V) (nz : P ≠ ⊥) (pr : P ≠ ⊤)
    (finite : (Set.range fun k => P.map (ρ k)).Finite) : FiniteLineOrbit ρ := by
  let L := Set.range fun k => P.map (ρ k)
  change L.Finite at finite
  have stable (k : G) (_ : k ∈ (Set.univ : Set G)) : ∀ U ∈ L, U.map (ρ k) ∈ L := by
    rintro _ ⟨x,rfl⟩
    exact ⟨k*x,by dsimp only; rw [← Submodule.map_comp,map_mul]; rfl⟩
  let := finite.to_subtype
  obtain ⟨q,hq⟩ := finite_permutation ρ _ Subgroup.closure_univ L finite stable
  have mem : P ∈ L := ⟨1,by dsimp only; rw [map_one]; exact Submodule.map_id _⟩
  let U : Subrepresentation (ρ.comp q.ker.subtype) := {
    toSubmodule := P
    apply_mem_toSubmodule := by
      intro h w hw
      change ρ h.val w ∈ P
      exact hq _ h.property P mem ▸ (show ρ h.val w ∈ P.map (ρ h.val) from ⟨w,hw,rfl⟩) }
  have reducible : ¬ Representation.IsIrreducible (ρ.comp q.ker.subtype) := by
    intro _
    rcases eq_bot_or_eq_top U with h|h
    · exact nz (congrArg Subrepresentation.toSubmodule h)
    exact pr (congrArg Subrepresentation.toSubmodule h)
  obtain ⟨x,nx,hx⟩ := normal_line ρ irr prime q.ker reducible
  exact line_orbit ρ q x nx hx

include irr prime in
theorem orbit_of_normal (red : ¬ Representation.IsIrreducible (ρ.comp N.subtype))
    {g : G} (hg : g ∈ N) (ns : ¬ Scalar (ρ g)) : FiniteLineOrbit ρ := by
  let := Module.nontrivial_of_finrank_pos prime.pos
  obtain ⟨v,nz,hv⟩ := normal_line ρ irr prime N red
  obtain ⟨ι,e,diag⟩ := of_line ρ irr (QuotientGroup.mk' N) nz (by
    rw [QuotientGroup.ker_mk']; exact hv)
  rw [QuotientGroup.ker_mk'] at diag
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (ρ g)
  let P := End.eigenspace (ρ g) a
  let L := Set.range fun k => P.map (ρ k)
  have finite : L.Finite := by
    apply (coordinate_spaces e a).subset
    rintro _ ⟨k,rfl⟩
    refine ⟨ρ (k*g*k⁻¹),diag _ ((inferInstance : N.Normal).conj_mem g hg k),?_⟩
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [End.mem_eigenspace_iff,← End.mul_apply,← map_mul,inv_mul_cancel_right,
        map_mul,End.mul_apply,End.mem_eigenspace_iff.mp hy,map_smul]
    intro hx
    refine ⟨ρ k⁻¹ x,End.mem_eigenspace_iff.mpr ?_,?_⟩
    · rw [← End.mul_apply,← map_mul,show g*k⁻¹ = k⁻¹*(k*g*k⁻¹) by group,
        map_mul,End.mul_apply,End.mem_eigenspace_iff.mp hx,map_smul]
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  exact orbit_of_subspace ρ irr prime P ha (proper_eigen ns a) finite

end Diagonal

/-- In prime dimension a normal subgroup with a nonscalar element acts
irreducibly, unless there is a finite orbit in projective space. -/
theorem normal_prime [FiniteDimensional ℂ V] (irr : ρ.IsIrreducible)
    (prime : (finrank ℂ V).Prime) (infinite : ¬ FiniteLineOrbit ρ)
    (N : Subgroup G) [N.Normal] {g : G} (hg : g ∈ N) (ns : ¬ Scalar (ρ g)) :
    Representation.IsIrreducible (ρ.comp N.subtype) :=
  by_contra fun red => infinite (Diagonal.orbit_of_normal ρ irr prime N red hg ns)

end CatLib.Frobenius.External
