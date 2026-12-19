/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:27:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketComparison
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Finite sampling for a separating vector -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000



section
variable {E W U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

/-- Starting at an injective map, varying one coefficient produces at
most dim E exceptional values, by applying a left inverse. -/
theorem pencil (A M : E →ₗ[ℂ] W) (c : ℂ) (good : Function.Injective (A + c • M)) :
    ∃ t : Fin (finrank ℂ E + 1), Function.Injective (A + (t.val : ℂ) • M) := by
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr good)
  let I := Fin (finrank ℂ E + 1)
  let T : Module.End ℂ E := L.comp M
  by_contra! bad
  have ker (t : I) : ∃ x : E, (A + (t.val : ℂ) • M) x = 0 ∧ x ≠ 0 := by
    by_contra! h
    exact bad t ((injective_iff_map_eq_zero _).mpr h)
  choose x hx hn using ker
  let μ (i : I) := (c - (i.val : ℂ))⁻¹
  have inj : Function.Injective μ := by
    intro i j h
    have e : c - (i.val : ℂ) = c - (j.val : ℂ) := inv_injective h
    have eq : (i.val : ℂ) = (j.val : ℂ) := by linear_combination -e
    exact Fin.ext (Nat.cast_injective eq)
  have eig (i : I) : T.HasEigenvector (μ i) (x i) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn i⟩
    have ne : c - (i.val : ℂ) ≠ 0 := by
      intro h
      exact hn i ((injective_iff_map_eq_zero _).mp good _ (by rw [sub_eq_zero.mp h]; exact hx i))
    have g : (A + c • M) (x i) = (c - (i.val : ℂ)) • M (x i) := by
      have e := hx i
      rw [LinearMap.add_apply,LinearMap.smul_apply,add_eq_zero_iff_eq_neg] at e
      rw [LinearMap.add_apply,LinearMap.smul_apply,e,sub_smul]
      abel
    have eq : L ((A + c • M) (x i)) = x i := DFunLike.congr_fun hL (x i)
    rw [g,map_smul] at eq
    change L (M (x i)) = (c - (i.val : ℂ))⁻¹ • x i
    exact (inv_smul_eq_iff₀ ne).mpr eq.symm |>.symm
  have le := (T.eigenvectors_linearIndependent' μ inj x eig).fintype_card_le_finrank
  exact Nat.not_succ_le_self _ (by simpa only [I,Fintype.card_fin] using le)

theorem sample {ι : Type} (F : U →ₗ[ℂ] E →ₗ[ℂ] W) (v : ι → U) (s : Finset ι)
    (c : ι → ℂ) (b : U) (good : Function.Injective (F (b + ∑ i ∈ s, c i • v i))) :
    ∃ t : ι → Fin (finrank ℂ E + 1),
      Function.Injective (F (b + ∑ i ∈ s, ((t i).val : ℂ) • v i)) := by
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨fun _ => 0,by simpa using good⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_left_comm,add_comm (c i • v i),map_add,map_smul] at good
    obtain ⟨k,hk⟩ := pencil _ _ _ good
    rw [← map_smul,← map_add,add_right_comm] at hk
    obtain ⟨t,ht⟩ := ih _ hk
    refine ⟨Function.update t i k,?_⟩
    rw [Finset.sum_insert hi,Function.update_self,← add_assoc]
    have e (j : ι) (hj : j ∈ s) : Function.update t i k j = t j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have same : ∑ j ∈ s, ((Function.update t i k j).val : ℂ) • v j =
        ∑ j ∈ s, ((t j).val : ℂ) • v j := Finset.sum_congr rfl fun j hj => by rw [e j hj]
    rwa [same]

def evalQuotient (Z C : Submodule ℂ U) (L : Submodule ℂ (U →ₗ[ℂ] U)) :
    ↥Z →ₗ[ℂ] ↥L →ₗ[ℂ] (U ⧸ C) where
  toFun u := C.mkQ.comp ((LinearMap.applyₗ (R := ℂ) u.val).comp L.subtype)
  map_add' u v := by
    ext f
    exact (congrArg C.mkQ (map_add f.val u.val v.val)).trans (map_add C.mkQ _ _)
  map_smul' a u := by
    ext f
    exact (congrArg C.mkQ (map_smul f.val a u.val)).trans (map_smul C.mkQ _ _)

theorem evalQuotient_iff (Z C : Submodule ℂ U) (L : Submodule ℂ (U →ₗ[ℂ] U)) (u : Z) :
    Function.Injective (evalQuotient Z C L u) ↔
      ∀ f : L, f.val u.val ∈ C → f = 0 := by
  rw [injective_iff_map_eq_zero]
  change (∀ f : L, C.mkQ (f.val u.val) = 0 → f = 0) ↔ _
  simp only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

end

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))

theorem evaluate_iff (u : frames B p q) :
    Function.Injective (evalQuotient (frames B p q) (allValues B p q) (commutant B p q) u) ↔
      Separates B p q u.val := evalQuotient_iff _ _ _ u

variable [FiniteDimensional ℂ B]

/-- In any basis of the admissible space, coefficients 0 through the dimension
of the packet commutant suffice. The endomorphism can be chosen anew at
each point of this finite grid. -/
theorem grid_iff {ι : Type} [Fintype ι] (e : Basis ι ℂ (frames B p q)) :
    Collapses B p q ↔
    ∀ t : ι → Fin (finrank ℂ (commutant B p q) + 1),
      ∃ f : commutant B p q, f ≠ 0 ∧
        f.val (∑ i, ((t i).val : ℂ) • (e i).val) ∈ allValues B p q := by
  constructor
  · intro h t
    exact h _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (e i).property)
  intro h u mem
  by_contra! fail
  have sep : Separates B p q u := by
    intro f m
    by_contra ne
    exact fail f ne m
  let v : frames B p q := ⟨u,mem⟩
  have good := (evaluate_iff B v).mpr sep
  have start : Function.Injective (evalQuotient (frames B p q) (allValues B p q) (commutant B p q)
      (0 + ∑ i, (e.repr v i) • e i)) := by
    rw [zero_add,e.sum_repr]
    exact good
  obtain ⟨t,ht⟩ := sample _ _ _ _ _ start
  rw [zero_add,evaluate_iff] at ht
  obtain ⟨f,ne,hf⟩ := h t
  apply ne
  apply ht f
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using hf

/-- Joint boundary detection for one irreducible system from a finite table
of nonzero solutions of homogeneous linear equations. -/
theorem detect_grid (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (pq : Gap p q) {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)
    {ι : Type} [Fintype ι] (e : Basis ι ℂ (frames B p q))
    (table : ∀ t : ι → Fin (finrank ℂ (commutant B p q) + 1),
      ∃ f : commutant B p q, f ≠ 0 ∧
        f.val (∑ i, ((t i).val : ℂ) • (e i).val) ∈ allValues B p q) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  obtain ⟨u,mem,sep⟩ := has_frames w p q c pq qc first
  exact Separates.excludes sep mem ((grid_iff B e).mpr table)

/-- Only finitely many patterns of memberships are used by the frame equations.
This chooses representatives, without assuming a decision procedure for
membership in an ordered face. -/
theorem face_representatives (n r : ℕ) {S : Finset ℕ} (p q : S) :
    ∃ A : Finset (OrderedFace n S), ∀ f : OrderedFace n S, ∃ g ∈ A,
      (∀ i j : S, bothEnds n r i j ∈ f.cut r ↔ bothEnds n r i j ∈ g.cut r) ∧
      (∀ i : S, packetStep n r p q i ∈ f.cut r ↔ packetStep n r p q i ∈ g.cut r) := by
  let mask (f : OrderedFace n S) : Set (S × S) × Set S :=
    ({ij | bothEnds n r ij.1 ij.2 ∈ f.cut r},{i | packetStep n r p q i ∈ f.cut r})
  let pick (m : Set.range mask) := m.property.choose
  have eq (m : Set.range mask) : mask (pick m) = m.val := m.property.choose_spec
  let := Fintype.ofFinite (Set.range mask)
  refine ⟨Finset.univ.image pick,fun f => ?_⟩
  let m : Set.range mask := ⟨mask f,f,rfl⟩
  refine ⟨pick m,Finset.mem_image_of_mem _ (Finset.mem_univ m),?_,?_⟩
  · intro i j
    exact Set.ext_iff.mp (congrArg Prod.fst (eq m).symm) (i,j)
  intro i
  exact Set.ext_iff.mp (congrArg Prod.snd (eq m).symm) i

end CatLib.Frobenius.External.Chord.PacketTest
