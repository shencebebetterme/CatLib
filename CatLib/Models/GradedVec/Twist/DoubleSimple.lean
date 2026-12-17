/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:45:23 +08:00
-/
module

public import CatLib.CategoryTheory.FGModuleSimple
public import CatLib.Models.GradedVec.Twist.DoubleBraided
public import CatLib.RepresentationTheory.ProjectiveRightAction
public import Mathlib.Algebra.Group.Conj

/-! # Simple modules of the twisted double

The projection p_b of v_a D is spanned by the transports r_x v_a with ax = xb.
For b = a these are precisely the operators of the projective representation
of C_G(a) with factor set θ_a. See Witherspoon, *The representation ring of
the twisted quantum double of a finite group*, §2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedVec MulOpposite
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}

/-- Right conjugation arrows a → b are elements x with ax = xb. -/
theorem isConj_iff_rightArrow {G : Type*} [Group G] {a b : G} :
    IsConj a b ↔ ∃ x : G, a*x=x*b := by
  rw [isConj_comm,isConj_iff]
  exact exists_congr fun x => by rw [mul_inv_eq_iff_eq_mul,eq_comm]

/-- Restriction of the multiplier θ_g to the centralizer of g. -/
def centralizerMultiplier (ω : G → G → G → kˣ) (g : G)
    (x y : Subgroup.centralizer ({g} : Set G)) : kˣ :=
  doubleTheta ω g x y

/-- The action of C_G(g) on V_g is a projective representation with multiplier θ_g. -/
def GradedVec.ConjugationAction.centralizerAction {V : Discrete G ⥤ ModuleCat.{u} k}
    (s : ConjugationAction ω V) (n : IsNormalizedAssociator ω) (g : G) :
    ProjectiveRightAction (centralizerMultiplier ω g) (V.obj ⟨g⟩) where
  act x := s.transport x.val (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm
  one := s.transport_one n g
  comp x y v := s.comp x.val y.val (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm
    (Subgroup.mem_centralizer_singleton_iff.mp y.property).symm v

namespace TwistedDouble
variable [Fintype G] {h : IsAssociatorCocycle ω} {n : IsNormalizedAssociator ω}
  {V : Type u} [AddCommGroup V] [Module k V] (ρ : RightRepresentation h n V)
local notation "E" => basis h n
local notation "D" => Algebra h n

/-- The projective representation of C_G(g) on the flux M p_g. -/
abbrev centralizerRepresentation (g : G) :
    ProjectiveRightAction (centralizerMultiplier ω g) (flux ρ g) :=
  (fluxAction ρ).centralizerAction n g

/-- If U ⊆ M_b contains all transports of v ∈ M_a to b, then U contains the
b-component of v d for every d ∈ D. -/
theorem projectFlux_act_mem {a b : G} (v : flux ρ a) (U : Submodule k (flux ρ b))
    (mem : ∀ (x : G) (p : a*x=x*b), fluxTransport ρ x p v ∈ U) (d : D) :
    projectFlux ρ b ((ρ d).unop v.val) ∈ U := by
  rw [← (basis h n).sum_repr d]
  simp only [map_sum, Finset.unop_sum, LinearMap.sum_apply, map_smul, unop_smul, LinearMap.smul_apply]
  apply U.sum_mem
  rintro ⟨g,x⟩ _
  apply U.smul_mem
  by_cases ag : a=g
  · subst g
    let t := rightConjugation x a
    let p : a*x=x*t := ConjugationAction.target_eq a x
    rw [← fluxTransport_apply ρ x p v]
    by_cases e : t=b
    · subst b
      have eq : projectFlux ρ t (fluxTransport ρ x p v).val = fluxTransport ρ x p v :=
        Subtype.ext (fluxTransport ρ x p v).property
      rw [eq]
      exact mem x p
    · have eq : projectFlux ρ b (fluxTransport ρ x p v).val = 0 :=
        Subtype.ext (by simp [projectFlux_homogeneous,e])
      rw [eq]
      exact U.zero_mem
  · rw [act_basis_of_ne ρ ag x v,map_zero]
    exact U.zero_mem

/-- The nonzero fluxes of a representation form a union of conjugacy classes. -/
theorem flux_nontrivial_of_isConj {a b : G} (e : IsConj a b) [Nontrivial (flux ρ a)] :
    Nontrivial (flux ρ b) := by
  obtain ⟨x,p⟩ := isConj_iff_rightArrow.mp e
  exact (fluxTransport ρ x p).injective.nontrivial

/-- An orbit support condition on the actual flux spaces of ρ. -/
def SupportedOn (g : G) : Prop := ∀ a, Nontrivial (flux ρ a) ↔ IsConj g a

/-- The flux decomposition gives dim V = ∑_a dim V p_a. -/
theorem finrank_eq_sum_flux [FiniteDimensional k V] :
    Module.finrank k V = ∑ a : G, Module.finrank k (flux ρ a) := by
  rw [(fluxDecomposition ρ).finrank_eq, Module.finrank_pi_fintype]

/-- The vector-space dimension of a module supported on [g] is |[g]| dim M_g.
This also holds for reducible modules supported on that orbit. -/
theorem finrank_of_supportedOn [FiniteDimensional k V] {g : G} (s : SupportedOn ρ g) :
    Module.finrank k V = Nat.card (conjugatesOf g) * Module.finrank k (flux ρ g) := by
  have rank (a : G) : Module.finrank k (flux ρ a) =
      if IsConj g a then Module.finrank k (flux ρ g) else 0 := by
    split
    · rename_i e
      obtain ⟨x,p⟩ := isConj_iff_rightArrow.mp e
      exact (fluxTransport ρ x p).finrank_eq.symm
    · rename_i e
      have := not_nontrivial_iff_subsingleton.mp (mt (s a).mp e)
      exact Module.finrank_zero_of_subsingleton
  change _ = Nat.card {a // IsConj g a} * _
  rw [finrank_eq_sum_flux ρ,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rw [Finset.sum_congr rfl (fun a _ => rank a),← Finset.sum_filter,Finset.sum_const,smul_eq_mul]

variable (M : RightModules h n)
local notation "R" => moduleRepresentation h n M

/-- Every nonzero module vector has a nonvanishing homogeneous component. -/
theorem exists_nonzero_projection {v : V} (hv : v ≠ 0) : ∃ g, projectFlux ρ g v ≠ 0 := by
  by_contra! vanish
  apply hv
  apply (fluxDecomposition ρ).injective
  rw [map_zero]
  exact funext vanish

/-- Simplicity implies that any chosen nonzero homogeneous vector generates M. -/
theorem cyclic_of_simple (s : Simple M) {g : G} (v : flux R g) (hv : v ≠ 0)
    (w : underlying h n M) : ∃ d : D, ((R) d).unop v.val = w := by
  have gen := (isSimpleModule_iff_toSpanSingleton_surjective.mp
    ((FGModuleCat.simple_iff_isSimpleModule M).mp s)).2
  obtain ⟨d, hd⟩ := gen v.val (fun e => hv (Subtype.ext e)) w
  exact ⟨d.unop, hd⟩

/-- For a simple module with M_g ≠ 0, the support is exactly [g]. -/
theorem supportedOn_of_simple (s : Simple M) (g : G) [Nontrivial (flux R g)] :
    SupportedOn R g := by
  intro a
  refine ⟨fun nt => ?_, fun e => flux_nontrivial_of_isConj R e⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : flux R g)
  obtain ⟨w,hw⟩ := exists_ne (0 : flux R a)
  obtain ⟨d,hd⟩ := cyclic_of_simple M s v hv w.val
  by_contra ne
  have eq := projectFlux_act_mem R v (⊥ : Submodule k (flux R a))
    (fun x p => (ne (isConj_iff_rightArrow.mpr ⟨x,p⟩)).elim) d
  rw [hd, show projectFlux R a w.val = w from Subtype.ext w.property] at eq
  exact hw ((Submodule.mem_bot k).mp eq)

/-- The nonzero fibre of a simple double module is projectively irreducible over C_G(g). -/
theorem centralizer_irreducible_of_simple (s : Simple M) (g : G) [Nontrivial (flux R g)] :
    (centralizerRepresentation R g).Irreducible := by
  refine ⟨inferInstance, fun U stable => or_iff_not_imp_left.mpr fun ne => ?_⟩
  obtain ⟨v,hv,hv0⟩ := U.ne_bot_iff.mp ne
  apply top_unique
  intro w _
  obtain ⟨d,hd⟩ := cyclic_of_simple M s v hv0 w.val
  have mem := projectFlux_act_mem R v U (fun x p =>
    stable ⟨x,Subgroup.mem_centralizer_singleton_iff.mpr p.symm⟩ v hv) d
  rwa [hd, show projectFlux R g w.val = w from Subtype.ext w.property] at mem

/-- A submodule U determines the subspace U ∩ M_g of each homogeneous fibre. -/
def submoduleFlux (U : Submodule Dᵐᵒᵖ M) (g : G) : Submodule k (flux R g) where
  carrier := {v | v.val ∈ U}
  zero_mem' := U.zero_mem
  add_mem' := fun hx hy => U.add_mem hx hy
  smul_mem' c _ hx := U.smul_mem (algebraMap k Dᵐᵒᵖ c) hx

/-- Transport carries U ∩ M_a into U ∩ M_b for every arrow x : a → b. -/
theorem submoduleFlux_transport (U : Submodule Dᵐᵒᵖ M) {a b : G} (x : G) (p : a*x=x*b)
    {v : flux R a} (hv : v ∈ submoduleFlux M U a) :
    fluxTransport R x p v ∈ submoduleFlux M U b := by
  change (fluxTransport R x p v).val ∈ U
  rw [fluxTransport_apply]
  exact U.smul_mem (op (E (a,x))) hv

/-- If the support is [g], every nonzero submodule meets M_g nontrivially. -/
theorem submoduleFlux_ne_bot {g : G} (support : SupportedOn R g)
    (U : Submodule Dᵐᵒᵖ M) (hne : U ≠ ⊥) : submoduleFlux M U g ≠ ⊥ := by
  obtain ⟨v,hv,hv0⟩ := U.ne_bot_iff.mp hne
  obtain ⟨a,ha⟩ := exists_nonzero_projection R (v := v) hv0
  let w := projectFlux R a v
  have mem : w ∈ submoduleFlux M U a := U.smul_mem (op (E (a,1))) hv
  have e := (support a).mp ⟨w,0,ha⟩
  obtain ⟨x,p⟩ := isConj_iff_rightArrow.mp e.symm
  exact (submoduleFlux M U g).ne_bot_iff.mpr
    ⟨_,submoduleFlux_transport M U x p mem, (map_ne_zero_iff _ (fluxTransport R x p).injective).mpr ha⟩

/-- If the support is [g], every submodule containing M_g equals M. -/
theorem submodule_eq_top_of_flux {g : G} (support : SupportedOn R g)
    (U : Submodule Dᵐᵒᵖ M) (full : submoduleFlux M U g = ⊤) : U = ⊤ := by
  have all (a : G) (v : flux R a) : v ∈ submoduleFlux M U a := by
    by_cases hv : v = 0
    · rw [hv]; exact Submodule.zero_mem _
    obtain ⟨x,p⟩ := isConj_iff_rightArrow.mp ((support a).mp ⟨v,0,hv⟩)
    obtain ⟨w,rfl⟩ := (fluxTransport R x p).surjective v
    exact submoduleFlux_transport M U x p (by rw [full]; trivial)
  apply top_unique
  intro v _
  have hv : ∑ a, (projectFlux R a v).val ∈ U := U.sum_mem fun a _ => all a _
  exact (sum_flux R v) ▸ hv

/-- A right module is simple precisely when its support is one conjugacy class
[g] and its g-flux is an irreducible θ_g-projective representation of C_G(g). -/
theorem simple_iff_orbit_irreducible : Simple M ↔
    ∃ g, SupportedOn R g ∧ (centralizerRepresentation R g).Irreducible := by
  constructor
  · intro s
    have nt := (isSimpleModule_iff_toSpanSingleton_surjective.mp
      ((FGModuleCat.simple_iff_isSimpleModule M).mp s)).1
    obtain ⟨v,hv⟩ := exists_ne (0 : M)
    obtain ⟨g,hg⟩ := exists_nonzero_projection R (v := v) hv
    have : Nontrivial (flux R g) := ⟨_,_,hg⟩
    exact ⟨g,supportedOn_of_simple M s g, centralizer_irreducible_of_simple M s g⟩
  · rintro ⟨g,support,irr⟩
    have := irr.1
    have nt : Nontrivial M := (flux R g).subtype_injective.nontrivial
    rw [FGModuleCat.simple_iff_isSimpleModule, isSimpleModule_iff]
    refine ⟨fun U => or_iff_not_imp_left.mpr fun ne => submodule_eq_top_of_flux M support U ?_⟩
    apply Or.resolve_left (irr.2 (submoduleFlux M U g) ?_) (submoduleFlux_ne_bot M support U ne)
    intro x v hv
    exact submoduleFlux_transport M U x.val
      (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm hv

end TwistedDouble
end CatLib
