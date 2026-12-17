/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:35:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CliffordDegree
public import CatLib.FusionCategory.Frobenius.RankThreeReflections
public import CatLib.FusionCategory.Frobenius.RigidTriple

/-! # Integral models from the constituents on the ordered cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid Constituent RankOneUpdate
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace OrderedCover

variable {I : Type*} {n : ℕ} (w : Fin n → I)
abbrev perm := (endpointPerm n).comp (stabilizer w).subtype
abbrev Pure := (perm w).ker

def lift : stabilizer (id : Fin n → Fin n) →* Pure w where
  toFun g :=
    let h : g.val ∈ (endpointPerm n).ker := Equiv.ext fun i => congrFun g.property i
    ⟨⟨_,pure_le_stabilizer w h⟩,h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem onto : Function.Surjective (lift w) := by
  intro g
  have e : endpointPerm n g.val.val = 1 := g.property
  exact ⟨⟨g.val.val,funext fun i => DFunLike.congr_fun e i⟩,rfl⟩

variable {w} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

abbrev ordered : Representation ℂ (Pure w) V := ρ.comp (Pure w).subtype

abbrev component (U : Subrepresentation (ordered ρ)) :
    Representation ℂ (stabilizer (id : Fin n → Fin n)) U.toSubmodule :=
  U.toRepresentation.comp (lift w)

theorem simple (U : Subrepresentation (ordered ρ)) (h : IsAtom U) :
    (component ρ U).IsIrreducible := by
  have irr := irreducible_of_atom h
  have ne : (⊥ : Subrepresentation (component ρ U)) ≠ ⊤ := by
    intro e
    apply (bot_ne_top : (⊥ : Subrepresentation U.toRepresentation) ≠ ⊤)
    symm
    apply bot_unique
    intro x hx
    exact (show x ∈ (⊥ : Subrepresentation (component ρ U)) by rw [e]; exact hx)
  refine { exists_pair_ne := ⟨_,_,ne⟩,eq_bot_or_eq_top := ?_ }
  intro P
  let Q : Subrepresentation U.toRepresentation := {
    toSubmodule := P.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      obtain ⟨k,rfl⟩ := onto w g
      exact P.apply_mem_toSubmodule k hv }
  rcases eq_bot_or_eq_top Q with e|e
  · exact Or.inl (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊥ : Subrepresentation U.toRepresentation)
      from by rw [e])
  exact Or.inr (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊤ : Subrepresentation U.toRepresentation)
    from by rw [e])

theorem component_quasi (U : Subrepresentation (ordered ρ))
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) :
    ∀ g ∈ twists (stabilizer (id : Fin n → Fin n)), QuasiUnipotent (component ρ U) g := by
  intro g hg
  obtain ⟨m,hm,k,hk⟩ := q (lift w g).val hg
  refine ⟨m,hm,k,?_⟩
  have step (v : U.toSubmodule) :
      (((component ρ U (g^m) - 1) v).val) = (ρ ((lift w g).val^m) - 1) v.val := by
    rw [← Subgroup.coe_pow,← map_pow]
    rfl
  have pow (i : ℕ) (v : U.toSubmodule) :
      (((component ρ U (g^m) - 1)^i) v).val = ((ρ ((lift w g).val^m) - 1)^i) v.val := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',pow_succ' _ i,End.mul_apply,End.mul_apply,step,ih]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [pow,hk]
  rfl

variable [FiniteDimensional ℂ V]

theorem integral_of_components (irr : ρ.IsIrreducible)
    (test : ∀ U : Subrepresentation (ordered ρ), IsAtom U → IntegralModel (component ρ U)) :
    IntegralModel ρ := by
  have ss := Boundary.normal_restriction ρ (Pure w) (inferInstance : ρ.IsSemisimpleRepresentation)
  have fg : Group.FG (Pure w) := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,(intervalGenerators_kernel w).symm,intervalGenerators_finite w⟩)
  have ic : IntegralCharacter (ordered ρ) := by
    intro g
    suffices ∀ μ, End.HasEigenvalue (ordered ρ g) μ → IsIntegral ℤ μ by
      simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues _ this 1
    intro μ h
    obtain ⟨U,atU,e⟩ := eigenvalue_on_atom ss h
    obtain ⟨k,rfl⟩ := onto w g
    exact (test U atU).stableSpan.integral k e
  obtain ⟨L,fin,full,stable⟩ := (stableSpan_iff_character _).mpr ic
  exact integralModel_of_stableSpan irr (stableSpan_of_kernel ρ (perm w) L fin full
    (fun g hg => stable ⟨g,hg⟩))

theorem component_degree (irr : ρ.IsIrreducible)
    (red : ¬ (ordered ρ).IsIrreducible) (U : Subrepresentation (ordered ρ)) (atU : IsAtom U) :
    finrank ℂ U.toSubmodule ∣ finrank ℂ V ∧ finrank ℂ U.toSubmodule < finrank ℂ V := by
  have lt : U.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr fun e =>
    red (isSimpleOrder_iff_isAtom_top.mpr ((show U = ⊤ from SetLike.ext fun x =>
      show x ∈ U.toSubmodule ↔ x ∈ (⊤ : Submodule ℂ V) by rw [e]) ▸ atU))
  exact ⟨normal_degree ρ _ irr U atU,(Submodule.finrank_lt_finrank_of_lt lt).trans_eq (finrank_top ℂ V)⟩

end OrderedCover

open OrderedCover

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

theorem intervalReflections_of_small (d : finrank ℂ V ≤ 2)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) : IntervalReflections ρ := by
  intro g hg
  by_cases small : finrank ℂ V ≤ 1
  · obtain ⟨x,f,e⟩ := factor (ρ g - (1 : ℂ) • 1) ((Submodule.finrank_le _).trans small)
    exact ⟨1,1,x,f,by decide,one_pow _,by rw [← e,add_sub_cancel]⟩
  have := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (ρ g)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have cycl := Reflection.quasi_cyclotomic ρ (q g (intervalGenerators_twist w hg)) a v hv.2
    hv.apply_eq_smul
  obtain ⟨m,hm,e⟩ := isOfFinOrder_iff_pow_eq_one.mp cycl
  let L := ρ g - a • 1
  have ne : LinearMap.ker L ≠ ⊥ := by
    intro eq
    have mem : v ∈ LinearMap.ker L := sub_eq_zero.mpr hv.apply_eq_smul
    rw [eq] at mem
    exact hv.2 mem
  have := LinearMap.finrank_range_add_finrank_ker L
  have pos := mt Submodule.finrank_eq_zero.mp ne
  obtain ⟨x,f,eq⟩ := factor L (by omega)
  exact ⟨a,m,x,f,hm,e,by rw [← eq]; exact (add_sub_cancel _ _).symm⟩

/-- If restriction to the ordered cover is reducible, only degrees
that occur as proper divisors of the ambient rank can enter the test. -/
theorem integralModel_of_small_components (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (small : ∀ U : Subrepresentation (ordered ρ), IsAtom U → finrank ℂ U.toSubmodule ≤ 2) :
    IntegralModel ρ := by
  refine integral_of_components ρ irr ?_
  intro U atU
  have dim := small U atU
  have qu := component_quasi ρ U q
  exact integralModel_rank_three_reflections _ (OrderedCover.simple ρ U atU) qu
    (intervalReflections_of_small _ dim qu) (by omega)

theorem integralModel_of_reducible (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (red : ¬ (ordered ρ).IsIrreducible)
    (dim : finrank ℂ V ≤ 5 ∨ (finrank ℂ V).Prime) : IntegralModel ρ := by
  apply integralModel_of_small_components ρ irr q
  intro U atU
  obtain ⟨dvd,lt⟩ := component_degree ρ irr red U atU
  rcases dim with d|p
  · obtain ⟨k,hk⟩ := dvd
    by_contra! bad
    have : 2 ≤ k := by
      by_contra! sm
      interval_cases k <;> simp_all
    have := Nat.mul_le_mul bad this
    omega
  rcases (Nat.dvd_prime p).mp dvd with e|e <;> omega


end CatLib.Frobenius.External
