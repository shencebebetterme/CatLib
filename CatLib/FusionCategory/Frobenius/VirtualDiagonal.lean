/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:25:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalLog
public import CatLib.FusionCategory.Frobenius.FiniteLines
public import CatLib.FusionCategory.Frobenius.IntegralCharacter
public import CatLib.FusionCategory.Frobenius.RankTwoSpan
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Schreier

/-! # Parabolic rigidity for representations with a finite orbit of lines -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module Constituent Boundary
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G Q V ι : Type} [Group G] [Group Q] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)

/-- One nonzero vector whose line has finite orbit. -/
def FiniteLineOrbit : Prop :=
  ∃ v : V, v ≠ 0 ∧ (Set.range fun g => (Submodule.span ℂ {v}).map (ρ g)).Finite

namespace Diagonal

theorem of_line (irr : ρ.IsIrreducible) (q : G →* Q)
    {v : V} (nz : v ≠ 0) (fixed : ∀ g ∈ q.ker, ∃ c : ℂ, c • v = ρ g v) :
    ∃ (ι : Type) (e : Basis ι ℂ V), ∀ g ∈ q.ker, Aligned e (ρ g) := by
  let w (g) := ρ g v
  obtain ⟨κ,t,_,span,ind⟩ := exists_linearIndependent' ℂ w
  let e := Basis.mk ind (span.trans (irreducible_orbit_span irr nz)).ge
  refine ⟨κ,e,?_⟩
  intro g hg i
  let x := t i
  have hi : e i = ρ x v := by rw [show e = _ from rfl,Basis.coe_mk]; rfl
  obtain ⟨c,hc⟩ := fixed (x⁻¹*g*x) (by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hg,mul_one,inv_mul_cancel])
  have eq : ρ g (e i) = c • e i := by
    rw [hi,← map_smul,hc,← End.mul_apply,← map_mul,← End.mul_apply,← map_mul]
    congr 2
    group
  rw [entry,eq]
  simp

theorem of_orbit (irr : ρ.IsIrreducible) (h : FiniteLineOrbit ρ) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : G →* Q) (_ : Function.Surjective q)
      (ι : Type) (e : Basis ι ℂ V), ∀ g ∈ q.ker, Aligned e (ρ g) := by
  obtain ⟨v,nz,fin⟩ := h
  let P := Submodule.span ℂ {v}
  let L := Set.range fun g => P.map (ρ g)
  let : Finite L := fin.to_subtype
  have stable (g : G) (_ : g ∈ (Set.univ : Set G)) : ∀ U ∈ L, U.map (ρ g) ∈ L := by
    rintro _ ⟨x,rfl⟩
    exact ⟨g*x,by dsimp only; rw [← Submodule.map_comp,map_mul]; rfl⟩
  obtain ⟨p,hp⟩ := finite_permutation ρ _ Subgroup.closure_univ L fin stable
  refine ⟨p.range,inferInstance,inferInstance,p.rangeRestrict,p.rangeRestrict_surjective,
    of_line ρ irr _ nz ?_⟩
  intro g hg
  have mem : P ∈ L := ⟨1,by dsimp only; rw [map_one]; exact Submodule.map_id _⟩
  have eq := hp g (MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hg))) P mem
  apply Submodule.mem_span_singleton.mp
  change ρ g v ∈ P
  exact eq ▸ (show ρ g v ∈ P.map (ρ g) from ⟨v,Submodule.mem_span_singleton_self _,rfl⟩)

variable [FiniteDimensional ℂ V] [Finite Q]
    (e : Basis ι ℂ V) (q : G →* Q) (onto : Function.Surjective q)
    (diag : ∀ g ∈ q.ker, Aligned e (ρ g))
    {S : Set G} (quasi : ∀ g ∈ S, QuasiUnipotent ρ g)
    (rig : Parabolic S (Rep.of (ρ.linHom ρ)))

include diag onto quasi rig in
theorem periodic (g : G) : Periodic ρ g := by
  let x := g ^ orderOf (q g)
  have hx : x ∈ q.ker := by
    rw [MonoidHom.mem_ker]; unfold x; rw [map_pow,pow_orderOf_eq_one]
  let := e.linearIndependent.finite
  let := Fintype.ofFinite ι
  choose m pos root using rigid_entry e ρ q diag onto quasi rig x hx
  apply Periodic.root (orderOf_pos (q g))
  refine ⟨∏ i, m i,Finset.prod_pos fun i _ => pos i,?_⟩
  apply e.ext
  intro i
  have ev (n : ℕ) : ρ (x^n) (e i) = entry e (ρ x) i ^ n • e i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,End.mul_apply,ih,map_smul,diag x hx,smul_smul,pow_succ]
  change ρ (x^_) (e i) = e i
  obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [ev,ha,pow_mul,root,one_pow,one_smul]

end Diagonal

theorem periodic_of_finite_line [FiniteDimensional ℂ V] (irr : ρ.IsIrreducible)
    {S : Set G} (quasi : ∀ g ∈ S, QuasiUnipotent ρ g)
    (rig : Parabolic S (Rep.of (ρ.linHom ρ))) (h : FiniteLineOrbit ρ) (g : G) :
    Periodic ρ g := by
  obtain ⟨Q,grp,fin,q,onto,ι,e,diag⟩ := Diagonal.of_orbit ρ irr h
  exact Diagonal.periodic ρ e q onto diag quasi rig g

theorem integralModel_of_finite_line [Group.FG G] [FiniteDimensional ℂ V] (irr : ρ.IsIrreducible)
    {S : Set G} (quasi : ∀ g ∈ S, QuasiUnipotent ρ g)
    (rig : Parabolic S (Rep.of (ρ.linHom ρ))) (h : FiniteLineOrbit ρ) :
    IntegralModel ρ := by
  apply (integralModel_iff_character ρ irr).mpr
  intro g
  obtain ⟨m,hm,t⟩ := periodic_of_finite_line ρ irr quasi rig h g
  rw [map_pow] at t
  exact RankTwo.trace_integral ⟨m,hm,t⟩

/-- In the finitely generated case the whole image is finite. -/
theorem finite_image_of_finite_line [Group.FG G] [FiniteDimensional ℂ V] (irr : ρ.IsIrreducible)
    {S : Set G} (quasi : ∀ g ∈ S, QuasiUnipotent ρ g)
    (rig : Parabolic S (Rep.of (ρ.linHom ρ))) (h : FiniteLineOrbit ρ) :
    (Set.range ρ).Finite := by
  obtain ⟨Q,grp,fin,q,onto,ι,e,diag⟩ := Diagonal.of_orbit ρ irr h
  let f := ρ.toHomUnits.comp q.ker.subtype
  have comm (g k : f.range) : g*k = k*g := by
    obtain ⟨_,x,rfl⟩ := g
    obtain ⟨_,y,rfl⟩ := k
    apply Subtype.ext
    apply Units.ext
    change ρ x.val * ρ y.val = ρ y.val * ρ x.val
    apply e.ext
    intro i
    rw [End.mul_apply,End.mul_apply,diag _ x.property,diag _ y.property,map_smul,map_smul,
      diag _ x.property,diag _ y.property,smul_comm]
  let : CommGroup f.range := { __ := (inferInstance : Group f.range), mul_comm := comm }
  let : Group.FG f.range := Group.fg_of_surjective f.rangeRestrict_surjective
  have finite : Finite f.range := by
    apply CommGroup.finite_of_fg_isMulTorsion
    rintro ⟨_,g,rfl⟩
    obtain ⟨m,hm,eq⟩ := periodic_of_finite_line ρ irr quasi rig h g.val
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,Subtype.ext ?_⟩
    change f g ^ m = 1
    rw [← map_pow]
    exact Units.ext eq
  choose s hs using onto
  let R (p : f.range × Q) := p.1.val.val * ρ (s p.2)
  apply (Set.finite_range R).subset
  rintro _ ⟨g,rfl⟩
  let a : q.ker := ⟨g * (s (q g))⁻¹,by simp [MonoidHom.mem_ker,hs]⟩
  refine ⟨(f.rangeRestrict a,q g),?_⟩
  change ρ (g * (s (q g))⁻¹) * ρ (s (q g)) = ρ g
  rw [← map_mul,inv_mul_cancel_right]

end CatLib.Frobenius.External
