/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:46:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Minuscule
public import CatLib.Modular.WZW.Pairing
public import CatLib.Modular.WZW.Twist
import CatLib.LieTheory.RootSystem.InversionLength

/-! # Weyl orbits of minuscule WZW weights

A minuscule weight pairs with every coroot in the interval `[-1,1]`.
The distinct weights in its Weyl orbit index the minuscule representation.
For simply laced types the comark sum tests this condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open RootPairing QuantumGroup
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

/-- All root strings have at most one step. This condition includes the zero weight. -/
def IsMinuscule : Prop :=
  ∀ i, |t.levelForm.form a.vector ((t.rootPairing ℝ).coroot i)| ≤ 1

theorem minuscule_iff_of_simply_laced (hl : t.lacing = 1) :
    a.IsMinuscule ↔ t.level a.val ≤ 1 := by
  let P := t.rootPairing ℝ
  have eval : P.root' (t.base ℝ).highestRoot a.vector = (t.level a.val : ℝ) := by
    rw [t.highestRoot_apply]
    simp [vector_pairing, DynkinType.level]
  constructor
  · intro h
    have e := (abs_le.mp (h (t.base ℝ).highestRoot)).2
    rw [← t.levelForm.root_apply_of_length_two t.highestCoroot_norm, eval] at e
    exact_mod_cast e
  intro h
  have norm (i) : t.levelForm.form (P.coroot i) (P.coroot i) = 2 := by
    have step (j l) (h : t.levelForm.form (P.coroot j) (P.coroot j) = 2) :
        t.levelForm.form (P.coroot (P.reflectionPerm l j))
          (P.coroot (P.reflectionPerm l j)) = 2 := by
      rw [P.coroot_reflectionPerm]
      exact (t.levelForm.isOrthogonal_reflection l _ _).trans h
    refine (t.base ℝ).induction_reflect i (fun j => step j j) ?_ (fun j l e _ => step j l e)
    intro j hj
    obtain ⟨l,e⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
    have hs : t.corootScale l = 1 := by
      rcases t.d_eq_one_or_lacing l with f | f <;> simp [DynkinType.corootScale, f, hl]
    rw [← show (t.simpleIndex ℝ l).val = j from congrArg Subtype.val e,
      t.simple_coroot, t.levelForm_entry, t.cartan_diag, hs]
    norm_num
  have dom : ∀ j ∈ (t.base ℝ).support, 0 ≤ P.root' j a.vector := by
    intro j hj
    obtain ⟨l,e⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
    rw [t.levelForm.root_apply_of_length_two (norm j),
      ← show (t.simpleIndex ℝ l).val = j from congrArg Subtype.val e,
      t.simple_coroot, vector_pairing]
    positivity
  have bound (i) : P.root' i a.vector ≤ 1 := by
    refine (root'_le_root'_highestRoot dom i).trans ?_
    rw [eval]
    exact_mod_cast h
  intro i
  let := P.indexNeg
  have e := bound (-i)
  simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at e
  rw [← t.levelForm.root_apply_of_length_two (norm i)]
  exact abs_le.mpr ⟨neg_le.mp e, bound i⟩

theorem minuscule_level_one (a : Weight t 1) (hl : t.lacing = 1) : a.IsMinuscule :=
  (a.minuscule_iff_of_simply_laced hl).mpr a.property

/-- Unshifted Weyl action on a highest weight in the integral lattice. -/
def translate (w : t.WeylGroup) : t.levelForm.lattice :=
  ⟨w.val a.vector, t.levelForm.stable w a.vector⟩

/-- Weight set, with stabilizers removed. -/
abbrev Orbit := ↥(Set.range a.translate)

instance orbitFintype : Fintype a.Orbit := Fintype.ofFinite _

/-- The highest element of the orbit. -/
def orbitTop : a.Orbit := ⟨a.vector, 1, rfl⟩

/-- Reflection through a simple root, restricted to the orbit. -/
def orbitReflect (i : Fin t.rank) (x : a.Orbit) : a.Orbit :=
  let s := t.weylEquiv (weylGroup.ofIdx (t.rootPairing ℝ) (t.simpleIndex ℝ i))
  ⟨⟨s.val x.val, t.levelForm.stable s x.val⟩, by
    obtain ⟨w,hw⟩ := x.property
    exact ⟨s * w, Subtype.ext (congrArg (fun z : t.levelForm.lattice => s.val z) hw)⟩⟩

/-- Simple reflection induction on the unshifted orbit. -/
theorem orbit_induction {p : a.Orbit → Prop} (ht : p a.orbitTop)
    (hs : ∀ i x, p x → p (a.orbitReflect i x)) (x : a.Orbit) : p x := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  rcases x with ⟨_,w,rfl⟩
  obtain ⟨v,rfl⟩ := t.weylEquiv.surjective w
  obtain ⟨l,rfl⟩ := LieTheory.WeylWord.exists_word (t.base ℝ) v
  induction l with
  | nil => simp only [LieTheory.WeylWord.eval_nil, map_one]; exact ht
  | cons j l ih =>
    obtain ⟨i,rfl⟩ := (t.simpleIndex ℝ).surjective j
    simp only [LieTheory.WeylWord.eval_cons, map_mul]
    exact hs i _ ih

theorem orbit_coord (i : Fin t.rank) (x : a.Orbit) (j : Fin t.rank) :
    t.dynkinCoordinates (a.orbitReflect i x).val j =
      t.dynkinCoordinates x.val j - t.dynkinCoordinates x.val i * t.cartan i j := by
  apply Int.cast_injective (α := ℝ)
  rw [t.dynkinCoordinates_apply, Int.cast_sub, Int.cast_mul, t.dynkinCoordinates_apply,
    t.dynkinCoordinates_apply]
  simp only [orbitReflect, t.weylEquiv_reflection, coreflection_apply, t.simple_coroot,
    LinearMap.map_sub₂, LinearMap.map_smul₂, smul_eq_mul, t.levelForm_entry]
  rw [t.levelForm.symmetric.eq (x.val : Fin t.rank → ℝ) (Pi.single i 1), t.levelForm_simple]
  unfold DynkinType.corootScale
  ring

theorem orbit_bound (ha : a.IsMinuscule) (x : a.Orbit) (i : Fin t.rank) :
    -1 ≤ t.dynkinCoordinates x.val i ∧ t.dynkinCoordinates x.val i ≤ 1 := by
  rcases x with ⟨_,w,rfl⟩
  obtain ⟨w,rfl⟩ := t.weylEquiv.surjective w
  let y := (t.rootPairing ℝ).coroot (t.simpleIndex ℝ i)
  have e := t.levelForm.invariant (t.weylEquiv w) a.vector ((t.weylEquiv w)⁻¹.val y)
  rw [show (t.weylEquiv w).val ((t.weylEquiv w)⁻¹.val y) = y from
    (t.weylEquiv w).val.apply_symm_apply y] at e
  have h : |(t.dynkinCoordinates (a.translate (t.weylEquiv w)) i : ℝ)| ≤ 1 := by
    rw [t.dynkinCoordinates_apply, ← t.simple_coroot ℝ i, translate]
    dsimp only
    rw [e, ← map_inv, DynkinType.weylEquiv, LieTheory.Affine.weylCoweightEquiv_val,
      Subgroup.coe_inv, inv_inv, RootPairing.Equiv.coweightEquiv_apply]
    unfold y
    rw [RootPairing.Hom.coroot_coweightMap_apply]
    exact ha _
  exact_mod_cast abs_le.mp h

/-- The orbit supplies the integral string data for the quantum group action. -/
def minusculeOrbit (ha : a.IsMinuscule) : MinusculeOrbit (t.quantumDatum k).A a.Orbit where
  label := ⟨fun x => t.dynkinCoordinates x.val, fun _ _ h =>
    Subtype.ext (t.dynkinCoordinates.injective h)⟩
  reflect := a.orbitReflect
  coord := a.orbit_coord
  bound := a.orbit_bound ha

theorem minusculeOrbit_top (ha : a.IsMinuscule) (i : Fin t.rank) :
    (a.minusculeOrbit ha).label a.orbitTop i = (a.val i : ℤ) :=
  congrFun (t.dynkinCoordinates.apply_symm_apply _) i

end CatLib.WZW.Weight
