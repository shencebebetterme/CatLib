/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:08:50 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeFusion
public import CatLib.Modular.WZW.SimpleHighest
public import CatLib.HopfAlgebra.Quantum.MinusculePair

/-! # Constituents of a tensor product of two minuscule modules

The minuscule Pieri rule predicts exactly the alcove labels occurring
as simple subquotients. For existence we take simultaneous sums over a
weight fiber, then pass to the simple quotient of its cyclic span. For
necessity we maximize the height of the second summand using reflections
through walls of the target label.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (a b c : Weight t k)
local notation "D" => t.quantumDatum k

/-- Every homogeneous highest vector gives the expected simple subquotient,
even in an ambient module that is not semisimple. -/
theorem subquotient_of_highest {X : t.WeightModules k} {x : X.obj.V}
    (hx : GradedHighest a.val X x) (ha : Realizable (D) a.val) :
    IsSubquotientOf (a.simpleModule ha) X := by
  let S := X.orbit hx.proj
  let z : S.toWeightModule.obj.V := (⟨x,1,by simp⟩ : S.space)
  have hz : GradedHighest a.val S.toWeightModule z :=
    GradedHighest.of_injective S.inclusion (fun _ _ e => Subtype.ext e) hx
  have cyc (v : S.toWeightModule.obj.V) : ∃ r, S.toWeightModule.obj.ρ r z = v := by
    obtain ⟨r,e⟩ := (show (v : S.space).val ∈ LinearMap.range (X.obj.eval x) from (v : S.space).property)
    exact ⟨r,Subtype.ext e⟩
  obtain ⟨f,hf,_⟩ := a.existsUnique_topMap hz (a.simpleVector_highest ha) cyc
  refine ⟨_, S.inclusion, f, inferInstance, epi_of_nonzero_to_simple ?_⟩
  intro h
  rw [h] at hf
  exact (a.simpleVector_highest ha).ne_zero hf.symm

/-- A graded simple subquotient forces its highest degree to occur in
the original module. -/
theorem degree_of_subquotient {X : t.WeightModules k} (ha : Realizable (D) a.val)
    (h : IsSubquotientOf (a.simpleModule ha) X) :
    ∃ i : X.Index, X.p.degree i = a.degree := by
  obtain ⟨Y,i,p,hi,hp⟩ := h
  let F := WeightModule.forget (D) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
  have inj : Function.Injective i.val.hom.hom := (ModuleCat.mono_iff_injective (F.map i)).mp inferInstance
  have sur : Function.Surjective p.val.hom.hom := (ModuleCat.epi_iff_surjective (F.map p)).mp inferInstance
  obtain ⟨y,hy⟩ := sur (a.simpleVector ha)
  let z := Y.p.proj a.degree y
  have nz : z ≠ 0 := by
    have e : (a.simpleModule ha).p.proj a.degree (p.val.hom.hom y) = p.val.hom.hom z :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm p a.degree)) y
    rw [hy, show (a.simpleModule ha).p.proj a.degree (a.simpleVector ha) =
      a.simpleVector ha from (a.simpleVector_highest ha).proj] at e
    intro eq
    rw [eq, map_zero] at e
    exact (a.simpleVector_highest ha).ne_zero e
  by_contra! ne
  apply nz
  apply inj
  have e : X.p.proj a.degree (i.val.hom.hom y) = i.val.hom.hom z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm i a.degree)) y
  rw [← e, map_zero]
  apply X.p.basis.ext_elem
  intro j
  rw [WeightBasis.proj_repr, ite_eq_right (ne j), map_zero, Finsupp.zero_apply]

variable (ha : a.IsMinuscule) (hb : b.IsMinuscule)

include ha hb in
/-- A positive minuscule Verlinde coefficient produces an actual highest
vector in the tensor product at the root of unity. -/
theorem minuscule_pair_highest (h : t.verlinde k a b c = 1) :
    ∃ z, GradedHighest c.val (a.minusculeModule ha ⊗ b.minusculeModule hb) z := by
  rw [a.verlinde_minuscule ha b c] at h
  have he : c.shifted - b.shifted ∈ Set.range a.translate := by
    by_contra hn
    simp [hn] at h
  let x : a.Orbit := ⟨_,he⟩
  have sum : x.val + b.vector = c.vector := by
    change (c.shifted - b.shifted) + b.vector = _
    rw [shifted_eq, shifted_eq]
    abel
  have add : (a.minusculeOrbit ha).label x + (b.minusculeOrbit hb).label b.orbitTop = c.degree := by
    apply t.dynkinCoordinates.symm.injective
    rw [t.lattice_add]
    change t.dynkinCoordinates.symm (t.dynkinCoordinates x.val) +
      t.dynkinCoordinates.symm (t.dynkinCoordinates b.vector) = c.vector
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, sum]
  have hd : (D).A.det ≠ 0 := by
    change t.cartan.transpose.det ≠ 0
    rw [Matrix.det_transpose]
    exact t.finiteCartan.det_pos.ne'
  obtain ⟨u,hx,hu⟩ := MinusculeOrbit.Pair.coefficients (D) (a.minusculeOrbit ha) hd x
  exact ⟨_, MinusculeOrbit.Pair.highest (D) (a.minusculeOrbit ha) (b.minusculeOrbit hb)
    c.val u hu ⟨(x,b.orbitTop),add⟩ hx⟩

include ha hb in
theorem minuscule_pair_subquotient (h : t.verlinde k a b c = 1) :
    ∃ hc : Realizable (D) c.val, IsSubquotientOf (c.simpleModule hc)
      (a.minusculeModule ha ⊗ b.minusculeModule hb) := by
  obtain ⟨z,hz⟩ := a.minuscule_pair_highest b c ha hb h
  exact ⟨⟨_,z,hz⟩, c.subquotient_of_highest hz _⟩

include ha hb in
/-- A dominant sum of two minuscule orbit points can be written with
the second point dominant. Reflecting a negative coordinate of the
second point fixes the sum and strictly increases the second height. -/
theorem dominant_minuscule_pair (x : a.Orbit) (y : b.Orbit)
    (hs : t.dynkinCoordinates x.val + t.dynkinCoordinates y.val = c.degree) :
    c.shifted - b.shifted ∈ Set.range a.translate := by
  let p := fun y : b.Orbit =>
    ∃ x : a.Orbit, t.dynkinCoordinates x.val + t.dynkinCoordinates y.val = c.degree
  let s := Finset.univ.filter p
  let ht := fun y : b.Orbit => t.height (t.dynkinCoordinates y.val)
  have sy : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hs⟩
  obtain ⟨v,hv,maximal⟩ := s.exists_max_image ht ⟨y,sy⟩
  obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hv).2
  have pos (i : Fin t.rank) : 0 ≤ t.dynkinCoordinates v.val i := by
    by_contra! hneg
    have ev : t.dynkinCoordinates v.val i = -1 := by
      have := b.orbit_bound hb v i
      omega
    have eu : t.dynkinCoordinates u.val i = 1 := by
      have h := congrFun hu i
      change t.dynkinCoordinates u.val i + t.dynkinCoordinates v.val i = (c.val i : ℤ) at h
      have := a.orbit_bound ha u i
      omega
    have reflect : t.dynkinCoordinates (b.orbitReflect i v).val =
        t.dynkinCoordinates v.val + t.cartan i := by
      funext j
      rw [orbit_coord, ev, neg_one_mul, sub_neg_eq_add, Pi.add_apply]
    have mem : b.orbitReflect i v ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.orbitReflect i u, ?_⟩
      rw [reflect, ← hu]
      funext j
      simp only [Pi.add_apply, orbit_coord, eu, one_mul]
      abel
    have e := maximal _ mem
    dsimp only [ht] at e
    rw [reflect, map_add, t.height_simple] at e
    have := t.d_pos i
    omega
  obtain ⟨w,hw⟩ := v.property
  have ev := t.dominant_unique b.vector v.val w (congrArg Subtype.val hw)
    (fun i => by simp [vector]) pos
  have e := congrArg t.dynkinCoordinates.symm hu
  rw [t.lattice_add, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ev] at e
  change u.val + b.vector = c.vector at e
  rw [shifted_eq, shifted_eq, add_sub_add_right_eq_sub, ← e, add_sub_cancel_right]
  exact u.property

include ha hb in
/-- For two minuscule inputs the coefficient is one exactly when the
simple graded highest module occurs as a subquotient of their tensor
product. The statement concerns occurrence before semisimplification. -/
theorem verlinde_minuscule_pair_iff :
    t.verlinde k a b c = 1 ↔
      ∃ hc : Realizable (D) c.val, IsSubquotientOf (c.simpleModule hc)
        (a.minusculeModule ha ⊗ b.minusculeModule hb) := by
  refine ⟨a.minuscule_pair_subquotient b c ha hb, ?_⟩
  rintro ⟨hc,h⟩
  obtain ⟨⟨x,y⟩,he⟩ := c.degree_of_subquotient hc h
  rw [a.verlinde_minuscule ha b c, ite_eq_left (a.dominant_minuscule_pair b c ha hb x y he)]

end CatLib.WZW.Weight
