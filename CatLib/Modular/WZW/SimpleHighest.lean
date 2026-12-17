/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:01:37 +08:00
-/
module

public import CatLib.Modular.WZW.HighestLine
public import CatLib.HopfAlgebra.Quantum.RealizedSimple
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Simple graded modules with a prescribed WZW highest weight

The highest line determines the kernel of the map from the universal
highest module onto any graded simple target. Thus two such targets for
the same label are isomorphic, with a unique isomorphism matching their
chosen highest vectors. The labels embed in the simple spectrum wherever
realizability has been established.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (a : Weight t k)
variable {X Y : t.WeightModules k} {x : X.obj.V} {y : Y.obj.V}
local notation "D" => t.quantumDatum k

section
variable {ℓ : ℕ} (a : Weight t ℓ)
  (fac : ∀ i, quantumFactorial ((t.quantumDatum k).param i) (a.val i) ≠ 0)
include fac

/-- A relation on a nonzero bounded highest vector holds on every simple
highest module of that label. The source need not be simple. -/
theorem annihilator_le_of_factorial [Simple Y] (hx : GradedHighest a.val X x) (hy : GradedHighest a.val Y y) :
    LinearMap.ker (X.obj.eval x) ≤ LinearMap.ker (Y.obj.eval y) := by
  intro r hr
  change X.obj.ρ r x = 0 at hr
  change Y.obj.ρ r y = 0
  by_contra hn
  obtain ⟨b,hb⟩ : ∃ b, Y.p.proj b (Y.obj.ρ r y) ≠ 0 := by
    by_contra! he
    obtain ⟨u,_,hu⟩ := Y.p.projectors.total
    change ∑ b ∈ u, Y.p.proj b = 1 at hu
    have e := LinearMap.congr_fun hu (Y.obj.ρ r y)
    rw [LinearMap.sum_apply, Module.End.one_apply, Finset.sum_eq_zero (fun i _ => he i)] at e
    exact hn e.symm
  obtain ⟨s,hs⟩ := WeightModule.proj_orbit_uniform (D) a.degree r b
  have hxs := (hs X x hx.proj).symm
  rw [hr, map_zero] at hxs
  have hys := hs Y y hy.proj
  rw [hys] at hb
  have hfix : Y.p.proj b (Y.obj.ρ s y) = Y.obj.ρ s y := by
    have e := Y.p.projectors.apply_of_mem (b := b) (x := Y.obj.ρ s y)
      ⟨Y.obj.ρ r y,hys⟩ b
    rw [ite_eq_left rfl] at e
    exact e
  obtain ⟨u,hu⟩ := Y.cyclic hfix hb y
  obtain ⟨c,hc⟩ := a.exists_topCoefficient_of_factorial fac (u * s)
  have ex := hc X x hx
  have ey := hc Y y hy
  rw [map_mul, Module.End.mul_apply, hxs, map_zero, map_zero] at ex
  have cz := (smul_eq_zero.mp ex.symm).resolve_right hx.ne_zero
  rw [map_mul, Module.End.mul_apply, hu, cz, zero_smul] at ey
  exact hy.ne_zero (hy.proj.symm.trans ey)

/-- Any graded simple highest module receives the unique map carrying
the generator of a cyclic graded highest module to its top vector. -/
theorem existsUnique_topMap_of_factorial [Simple Y] (hx : GradedHighest a.val X x)
    (hy : GradedHighest a.val Y y) (cyc : ∀ v : X.obj.V, ∃ r, X.obj.ρ r x = v) :
    ∃! f : X ⟶ Y, f.val.hom.hom x = y := by
  have surj : Function.Surjective (X.obj.eval x) := cyc
  let f := (X.obj.eval x).liftOfSurjective surj ⟨Y.obj.eval y, a.annihilator_le_of_factorial fac hx hy⟩
  have app (r : t.restricted k) : f (X.obj.ρ r x) = Y.obj.ρ r y :=
    LinearMap.equivOfSurjective_apply surj (a.annihilator_le_of_factorial fac hx hy)
  let g : X.obj ⟶ Y.obj := ⟨ModuleCat.ofHom f, fun u v => by
    obtain ⟨r,rfl⟩ := cyc v
    change f _ = Y.obj.ρ u (f _)
    rw [← Module.End.mul_apply, ← map_mul, app, app, map_mul, Module.End.mul_apply]⟩
  have hg : g ∈ WeightModule.homSubmodule X Y := by
    intro b
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨r,rfl⟩ := cyc v
    obtain ⟨s,hs⟩ := WeightModule.proj_orbit_uniform (D) a.degree r b
    change Y.p.proj b (f (X.obj.ρ r x)) = f (X.p.proj b (X.obj.ρ r x))
    rw [app, hs X x hx.proj, hs Y y hy.proj, app]
  refine ⟨⟨g,hg⟩, ?_, ?_⟩
  · have e := app 1
    rw [map_one, map_one, Module.End.one_apply, Module.End.one_apply] at e
    exact e
  · intro q hq
    apply WeightModule.hom_ext
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨r,rfl⟩ := cyc v
    rw [q.val.comm, hq]
    exact (app r).symm

theorem existsUnique_topIso_of_factorial [Simple X] [Simple Y] (hx : GradedHighest a.val X x)
    (hy : GradedHighest a.val Y y) :
    ∃! e : X ≅ Y, e.hom.val.hom.hom x = y := by
  obtain ⟨f,hf,hu⟩ := a.existsUnique_topMap_of_factorial fac hx hy (X.cyclic hx.proj hx.ne_zero)
  have nf : f ≠ 0 := by
    intro he
    rw [he] at hf
    exact hy.ne_zero hf.symm
  let := isIso_of_hom_simple nf
  exact ⟨asIso f, hf, fun e h => Iso.ext (hu e.hom h)⟩

end

/-- A relation on a nonzero bounded highest vector holds on every simple
highest module of that label. The source need not be simple. -/
theorem annihilator_le [Simple Y] (hx : GradedHighest a.val X x) (hy : GradedHighest a.val Y y) :
    LinearMap.ker (X.obj.eval x) ≤ LinearMap.ker (Y.obj.eval y) :=
  a.annihilator_le_of_factorial a.coord_factorial_ne_zero hx hy

/-- Any graded simple highest module receives the unique map carrying
the generator of a cyclic graded highest module to its top vector. -/
theorem existsUnique_topMap [Simple Y] (hx : GradedHighest a.val X x)
    (hy : GradedHighest a.val Y y) (cyc : ∀ v : X.obj.V, ∃ r, X.obj.ρ r x = v) :
    ∃! f : X ⟶ Y, f.val.hom.hom x = y :=
  a.existsUnique_topMap_of_factorial a.coord_factorial_ne_zero hx hy cyc

theorem existsUnique_topIso [Simple X] [Simple Y] (hx : GradedHighest a.val X x)
    (hy : GradedHighest a.val Y y) :
    ∃! e : X ≅ Y, e.hom.val.hom.hom x = y :=
  a.existsUnique_topIso_of_factorial a.coord_factorial_ne_zero hx hy

theorem label_eq_of_iso [Simple Y] {b : Weight t k} (hx : GradedHighest a.val X x)
    (hy : GradedHighest b.val Y y) (e : X ≅ Y) : a = b := by
  have hn : e.hom.val.hom.hom x ≠ 0 := by
    intro z
    have c : e.inv.val.hom.hom (e.hom.val.hom.hom x) = x :=
      congrArg (fun f : X ⟶ X => f.val.hom.hom x) e.hom_inv_id
    rw [z, map_zero] at c
    exact hx.ne_zero c.symm
  exact a.label_unique (hx.map e.hom hn) hy

variable (ha : Realizable (t.quantumDatum k) a.val)

/-- A chosen representative of the simple module of highest weight `a`. -/
abbrev simpleModule : t.WeightModules k := ha.simpleModule

theorem simple_simpleModule : Simple (a.simpleModule ha) := ha.simple_simpleModule

/-- The distinguished highest vector of the chosen representative. -/
def simpleVector : (a.simpleModule ha).obj.V := (a.exists_simple_of_realizable ha).choose_spec.2.choose

theorem simpleVector_highest : GradedHighest a.val (a.simpleModule ha) (a.simpleVector ha) :=
  (a.exists_simple_of_realizable ha).choose_spec.2.choose_spec

theorem simpleVector_cyclic (v : (a.simpleModule ha).obj.V) :
    ∃ r, (a.simpleModule ha).obj.ρ r (a.simpleVector ha) = v :=
  (a.simpleModule ha).cyclic (a.simpleVector_highest ha).proj
    (a.simpleVector_highest ha).ne_zero v

/-- The canonical map from the universal module to its finite simple target. -/
def simpleProjection : a.highestQuotient ⟶ (a.simpleModule ha).obj.asModuleRep :=
  (a.highestHomEquiv (a.simpleModule ha).obj).symm
    ⟨a.simpleVector ha, (a.simpleVector_highest ha).toBoundedHighest⟩

theorem simpleProjection_surjective : Function.Surjective (ModuleRep.linear (a.simpleProjection ha)).hom :=
  a.highestLift_surjective (a.simpleVector_highest ha).toBoundedHighest (a.simpleVector_cyclic ha)

/-- Any realization with a given highest vector is identified with the
chosen simple target when it is simple. -/
def simpleIso [Simple X] (hx : GradedHighest a.val X x) : a.simpleModule ha ≅ X :=
  (a.existsUnique_topIso (a.simpleVector_highest ha) hx).exists.choose

theorem simpleIso_vector [Simple X] (hx : GradedHighest a.val X x) :
    (a.simpleIso ha hx).hom.val.hom.hom (a.simpleVector ha) = x :=
  (a.existsUnique_topIso (a.simpleVector_highest ha) hx).exists.choose_spec

/-- On the minuscule locus the chosen simple target agrees with the explicit orbit model. -/
def simpleIsoMinuscule (h : a.IsMinuscule) : a.simpleModule ha ≅ a.minusculeModule h :=
  a.simpleIso ha (a.minuscule_gradedHighest h)

theorem simpleModule_iso_iff {b : Weight t k} (hb : Realizable (D) b.val) :
    Nonempty (a.simpleModule ha ≅ b.simpleModule hb) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact a.label_eq_of_iso (a.simpleVector_highest ha) (b.simpleVector_highest hb) e
  · rintro rfl
    exact ⟨Iso.refl _⟩

theorem simpleModule_hom_eq_zero {b : Weight t k} (hb : Realizable (D) b.val) (hne : a ≠ b)
    (f : a.simpleModule ha ⟶ b.simpleModule hb) : f = 0 := by
  by_contra hf
  let := isIso_of_hom_simple hf
  exact hne ((a.simpleModule_iso_iff ha hb).mp ⟨asIso f⟩)

/-- Distinct realizable alcove labels determine distinct simple classes
before taking the trace quotient. -/
def simpleClasses (t : DynkinType) (k : ℕ) :
    {a : Weight t k // Realizable (t.quantumDatum k) a.val} ↪ SimpleClass (t.WeightModules k) where
  toFun i := SimpleClass.of (i.val.simpleModule i.property)
  inj' i j e := Subtype.ext ((i.val.simpleModule_iso_iff i.property j.property).mp
    (SimpleClass.of_eq_iff.mp e))

/-- All type A alcove labels, uniformly over rank and level. -/
def simpleClassesA (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    Weight (.A n hn) k ↪ SimpleClass ((DynkinType.A n hn).WeightModules k) where
  toFun a := simpleClasses (.A n hn) k ⟨a, a.realizable_A⟩
  inj' _ _ e := congrArg Subtype.val ((simpleClasses (.A n hn) k).injective e)

end CatLib.WZW.Weight
