/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:00:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.DeformTests

/-! # Recovering entries from traces in a word basis
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
variable {K : Type} [Field K] {B : MRep G D K}

theorem Based.column {B : MRep G D R} (a : Based b o B) (g : G) :
    (gram b B).mulVec ((B g).col o) = fun i => (B (b i * g)).trace := by
  funext i
  change (∑ j, (B (b i * b j)).trace * B g j o) = (B (b i * g)).trace
  rw [map_mul]
  conv => rhs; rw [a.expansion g,Finset.mul_sum,Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [map_mul,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,mul_comm])

theorem Based.entry {B : MRep G D R} (a : Based b o B) (g : G) (i j : D) :
    B g i j = B (g * b j) i o := by
  rw [map_mul,Matrix.mul_apply]
  simp only [a.action,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem Based.eq_of_trace (a : Based b o B) (u : IsUnit (gram b B).det)
    {X : MRep G D K} (c : Based b o X) (e : ∀ g, (B g).trace = (X g).trace) : B = X := by
  have m : gram b B = gram b X := Matrix.ext fun i j => e _
  have h (g) : (B g).col o = (X g).col o := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr u)
    rw [a.column,m,c.column]
    exact funext fun i => e _
  refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
  rw [a.entry g i j,c.entry g i j]
  exact congrFun (h _) i

theorem solve_over {M : Matrix D D K} {x : D → K} {F : Subfield K}
    (u : IsUnit M.det) (m : ∀ i j, M i j ∈ F) (v : ∀ i, M.mulVec x i ∈ F) :
    ∀ i, x i ∈ F := by
  let N : Matrix D D F := Matrix.of fun i j => ⟨_,m i j⟩
  have e : F.subtype.mapMatrix N = M := rfl
  have j : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro h
    apply u.ne_zero
    rw [← e,← RingHom.map_det,h,map_zero]
  obtain ⟨w,s⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr j (fun i => ⟨_,v i⟩)
  have k : x = F.subtype ∘ w := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr u)
    funext i
    exact (congrArg F.subtype (congrFun s i)).symm.trans (F.subtype.map_mulVec N w i)
  rw [k]
  exact fun i => (w i).property

theorem Based.entries_mem (a : Based b o B) (u : IsUnit (gram b B).det) {F : Subfield K}
    (m : ∀ i j, (B (b i * b j)).trace ∈ F) (g : G)
    (v : ∀ i j, (B (b i * (g * b j))).trace ∈ F) : ∀ i j, B g i j ∈ F := by
  intro i j
  rw [a.entry g i j]
  refine solve_over (x := (B (g * b j)).col o) u m (fun k => ?_) i
  rw [a.column]
  exact v k j


theorem scalar_unit {B : MRep G D R} (u : IsUnit (gram b B).det) (f : R →+* S) :
    IsUnit (gram b (scalar f B)).det := by
  rw [← map_gram,← RingHom.map_det]
  exact u.map f

variable [Group.FG G] {ℓ : ℕ} [Fact ℓ.Prime]

theorem Based.finite_entries (a : Based b o B) (u : IsUnit (gram b B).det)
    [Algebra (ZMod ℓ) K] (v : ∀ g, IsIntegral (ZMod ℓ) (B g).trace) :
    ∃ F : Subfield K, Finite F ∧ ∀ i, encode B i ∈ F := by
  let f : (D × D) ⊕ Indices G D → G :=
    Sum.elim (fun p => b p.1 * b p.2) (fun p => b p.2.1 * (p.1.val * b p.2.2))
  let w := fun j => (B (f j)).trace
  let E := IntermediateField.adjoin (ZMod ℓ) (range w)
  have : FiniteDimensional (ZMod ℓ) E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact v _)
  have h (j) : w j ∈ E.toSubfield := IntermediateField.subset_adjoin _ _ (mem_range_self j)
  refine ⟨E.toSubfield,Module.finite_of_finite (ZMod ℓ) (M := E),?_⟩
  rintro ⟨s,i,j⟩
  exact a.entries_mem u (F := E.toSubfield) (fun k t => h (.inl (k,t))) s.val
    (fun k t => h (.inr (s,k,t))) i j
end CatLib.Frobenius.Deformation
