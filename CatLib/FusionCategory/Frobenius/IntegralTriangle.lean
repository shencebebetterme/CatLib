/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:21:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RigidReflection
public import CatLib.FusionCategory.Frobenius.TriangleDimension

/-! # From the parabolic tangent constraint to an integral model

The two difference images lie in the trace-zero hyperplane. Bounding
their intersection by the third centralizer gives exactly the strict
inequality required for reflection. A scalar central generator does
not affect the irreducibility test or integrality of traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module External Constituent RankOneUpdate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

theorem change_ker (g : G) : LinearMap.ker (changeBy ρ g) = central (ρ g) := by
  ext T
  change ρ g * (T * ρ g⁻¹) - T = 0 ↔ ∀ v, T (ρ g v) = ρ g (T v)
  rw [sub_eq_zero]
  constructor
  · intro h v
    have e := congrArg (fun U => U * ρ g) h
    rw [mul_assoc,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at e
    exact LinearMap.congr_fun e.symm v
  · intro h
    have e : T * ρ g = ρ g * T := LinearMap.ext h
    rw [← mul_assoc,← e,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem periodic_cyclotomic {g : G} (p : Periodic ρ g) : cyclotomic (ρ g) := by
  obtain ⟨n,hn,e⟩ := p
  rw [map_pow] at e
  exact cyclotomic.of_power hn e

theorem quasi_cyclotomic {g : G} (p : QuasiUnipotent ρ g) : cyclotomic (ρ g) := by
  intro x v nv ev
  have e : End.HasEigenvalue (ρ g) x := End.hasEigenvalue_of_hasEigenvector
    (x := v) ⟨End.mem_eigenspace_iff.mpr ev,nv⟩
  obtain ⟨m,hm,h⟩ := p
  rw [map_pow] at h
  obtain ⟨w,hw⟩ := (e.pow m).exists_hasEigenvector
  have he : End.HasEigenvalue ((ρ g)^m - 1) (x^m - 1) := by
    apply End.hasEigenvalue_of_hasEigenvector (x := w)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,hw.2⟩
    rw [LinearMap.sub_apply,hw.apply_eq_smul,End.one_apply,sub_smul,one_smul]
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m,hm,sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (he.isNilpotent_of_isNilpotent h))⟩

variable [FiniteDimensional ℂ V]

theorem dimension [Nontrivial V] {x y : G}
    (rig : LinearMap.range (changeBy ρ x) ⊓ LinearMap.range (changeBy ρ (x*y)) ≤
      (LinearMap.ker (changeBy ρ y)).map (changeBy ρ x)) :
    rigid (ρ x) (ρ y) (ρ (x*y)) := by
  let X := LinearMap.range (changeBy ρ x)
  let Z := LinearMap.range (changeBy ρ (x*y))
  have trace (g : G) : LinearMap.range (changeBy ρ g) ≤ LinearMap.ker (LinearMap.trace ℂ V) := by
    rintro _ ⟨T,rfl⟩
    change LinearMap.trace ℂ V (ρ.linHom ρ g T - T) = 0
    rw [map_sub,trace_conjugate,sub_self]
  have lt : X ⊔ Z < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun eq => ?_
    have le : X ⊔ Z ≤ LinearMap.ker (LinearMap.trace ℂ V) := sup_le (trace _) (trace _)
    rw [eq] at le
    have z : LinearMap.trace ℂ V 1 = 0 := le Submodule.mem_top
    rw [LinearMap.trace_one,Nat.cast_eq_zero] at z
    exact (finrank_pos (R := ℂ) (M := V)).ne' z
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top,Module.finrank_linearMap] at dim
  have rank (g) := (changeBy ρ g).finrank_range_add_finrank_ker
  simp only [Module.finrank_linearMap] at rank
  have ex := rank x
  have ez := rank (x*y)
  have sum := Submodule.finrank_sup_add_finrank_inf_eq X Z
  rw [change_ker] at rig
  have up := (Submodule.finrank_mono rig).trans (Submodule.finrank_map_le _ _)
  rw [change_ker ρ x] at ex
  rw [change_ker ρ (x*y)] at ez
  unfold X Z at dim sum
  unfold rigid cent
  rw [pow_two]
  omega

theorem integral_triangle_quasi (irr : ρ.IsIrreducible) {x y z : G}
    (gen : ∀ K : Subgroup G, x ∈ K → y ∈ K → z ∈ K → ⊤ ≤ K)
    (px : QuasiUnipotent ρ x) (py : QuasiUnipotent ρ y) (pt : QuasiUnipotent ρ (x*y))
    (pz : QuasiUnipotent ρ z) (scalar : ∃ u : ℂ, ρ z = u • 1)
    (rig : LinearMap.range (changeBy ρ x) ⊓ LinearMap.range (changeBy ρ (x*y)) ≤
      (LinearMap.ker (changeBy ρ y)).map (changeBy ρ x)) : IntegralModel ρ := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨u,hu⟩ := scalar
  let S : Set G := {x,x*y,z}
  have all : ⊤ ≤ Subgroup.closure S := by
    have a : x ∈ Subgroup.closure S := Subgroup.subset_closure (.inl rfl)
    have b : x*y ∈ Subgroup.closure S := Subgroup.subset_closure (.inr (.inl rfl))
    refine gen _ a ?_ (Subgroup.subset_closure (.inr (.inr rfl)))
    simpa using (Subgroup.closure S).mul_mem ((Subgroup.closure S).inv_mem a) b
  have fg : Group.FG G := Group.fg_iff.mpr ⟨S,eq_top_iff.mpr all,by simp [S]⟩
  have unip : ∀ g ∈ S, QuasiUnipotent ρ g := by
    rintro _ (rfl|rfl|rfl)
    · exact px
    · exact pt
    · exact pz
  have simple : simplePair (ρ x) (ρ (x*y)) := by
    intro M a t
    have st : ∀ g ∈ S, ∀ v ∈ M, ρ g v ∈ M := by
      rintro _ (rfl|rfl|rfl)
      · exact a
      · exact t
      · intro v hv
        rw [hu]
        exact M.smul_mem _ hv
    let P : Subrepresentation ρ := {
      toSubmodule := M
      apply_mem_toSubmodule := fun g => stable_closure ρ (M.restrictScalars ℤ)
        st unip g (all (Subgroup.mem_top _)) }
    change P.toSubmodule = ⊥ ∨ P.toSubmodule = ⊤
    rcases eq_bot_or_eq_top P with h|h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  have d := dimension ρ rig
  have c := quasi_cyclotomic ρ pt
  rw [map_mul] at d simple c
  have h := integral_traces (quasi_cyclotomic ρ px) (quasi_cyclotomic ρ py) c simple d
  rw [← map_mul] at h
  have tr : Traces (fun g : S => ρ g.val) := by
    apply h.change
    rintro ⟨g,hg⟩ f one a
    change IsIntegral ℤ (f (ρ g))
    rcases hg with rfl|rfl|rfl
    · exact a true
    · exact a false
    rw [hu,map_smul,smul_eq_mul]
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact (root_integral (quasi_cyclotomic ρ pz u v hv (by rw [hu]; rfl))).mul one
  have int : IntegralCharacter (ρ.comp (Subgroup.closure S).subtype) := by
    apply integral_on_closure ρ unip
    intro l hl
    obtain ⟨r,e⟩ : ∃ r, word (fun g : S => ρ g.val) r = ρ l.prod := by
      induction l with
      | nil => exact ⟨[],(map_one _).symm⟩
      | cons g l ih =>
        obtain ⟨r,e⟩ := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
        exact ⟨⟨g,hl g List.mem_cons_self⟩::r,by rw [word_cons,e,List.prod_cons,map_mul]⟩
    rw [← e]
    exact tr r
  exact (integralModel_iff_character ρ irr).mpr fun g => int ⟨g,all (Subgroup.mem_top _)⟩

theorem integral_triangle (irr : ρ.IsIrreducible) {x y z : G}
    (gen : ∀ K : Subgroup G, x ∈ K → y ∈ K → z ∈ K → ⊤ ≤ K)
    (px : Periodic ρ x) (py : Periodic ρ y) (pt : Periodic ρ (x*y))
    (pz : Periodic ρ z) (scalar : ∃ u : ℂ, ρ z = u • 1)
    (rig : LinearMap.range (changeBy ρ x) ⊓ LinearMap.range (changeBy ρ (x*y)) ≤
      (LinearMap.ker (changeBy ρ y)).map (changeBy ρ x)) : IntegralModel ρ := by
  exact integral_triangle_quasi ρ irr gen px.quasiUnipotent py.quasiUnipotent
    pt.quasiUnipotent pz.quasiUnipotent scalar rig

end CatLib.Frobenius.Reflection
