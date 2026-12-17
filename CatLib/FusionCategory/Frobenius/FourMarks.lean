/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:05:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeMarks
import Mathlib.Tactic.Group

/-! # Two generators of the ordered four-point group

The two adjacent pair twists generate modulo outer twists, even before
the torsion relations. The indices start at the last two strands.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000


abbrev a := generator 4 ⟨0,by decide⟩
abbrev b := generator 4 ⟨1,by decide⟩
abbrev c := generator 4 ⟨2,by decide⟩

private theorem adjacent (i j : Fin (4-1)) (h : i.val + 1 = j.val) :
    generator 4 i * generator 4 j * generator 4 i =
    generator 4 j * generator 4 i * generator 4 j := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation 4 r})
    (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i)
    (y := FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)
    (Relation.adjacent i j h.symm)
  simpa only [generator,PresentedGroup.of,map_mul] using e

theorem ab : a * b * a = b * a * b := adjacent _ _ rfl
theorem bc : b * c * b = c * b * c := adjacent _ _ rfl

theorem ac : Commute a c := by
  let i : Fin (4-1) := ⟨0,by decide⟩
  let j : Fin (4-1) := ⟨2,by decide⟩
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation 4 r})
    (x := FreeGroup.of i * FreeGroup.of j) (y := FreeGroup.of j * FreeGroup.of i)
    (Relation.distant i j (by decide))
  simpa only [Commute,SemiconjBy,a,c,i,j,generator,PresentedGroup.of,map_mul] using e

theorem complement : OuterTwist (c^2 * (b * c^2 * b)) := by
  have h := OuterTwist.complement 3
  simp only [fullTwist,around,map_one,mul_one,one_mul,map_mul,addStrand_generator] at h
  rw [pow_two]
  exact h

theorem other_end : OuterTwist (b^2 * (a * b^2 * a)) := by
  let d := c * b * a
  have hc : d * c = b * d := by
    dsimp only [d]
    rw [mul_assoc _ a,ac.eq,← mul_assoc,← bc,mul_assoc,mul_assoc,mul_assoc]
  have hb : d * b = a * d := by
    dsimp only [d]
    rw [mul_assoc c b,mul_assoc c (b * a),← ab,mul_assoc a b,← mul_assoc c,← ac.eq]
    group
  have h := complement.conjugate d
  change OuterTwist (MulAut.conj d (c^2 * (b * c^2 * b))) at h
  have e : MulAut.conj d c = b := by rw [MulAut.conj_apply,hc,mul_inv_cancel_right]
  have f : MulAut.conj d b = a := by rw [MulAut.conj_apply,hb,mul_inv_cancel_right]
  simpa only [map_mul (MulAut.conj d),map_pow (MulAut.conj d),e,f] using h

theorem swap {x y : GroupOn 4} (h : x*y*x = y*x*y) :
    x^2 * (y * x^2 * y) = y^2 * (x * y^2 * x) := by
  calc
    _ = x * (x*y*x) * (x*y) := by simp only [pow_two,mul_assoc]
    _ = x * (y*x*y) * (x*y) := by rw [h]
    _ = (x*y*x) * (y*x*y) := by simp only [mul_assoc]
    _ = (y*x*y) * (x*y*x) := by rw [h]
    _ = y * (x*y*x) * (y*x) := by simp only [mul_assoc]
    _ = y * (y*x*y) * (y*x) := by rw [h]
    _ = _ := by simp only [pow_two,mul_assoc]

def base : Set (GroupOn 4) := insert (a^2) (insert (b^2) {x | OuterTwist x})
abbrev K := Subgroup.closure base

theorem outer {x : GroupOn 4} (h : OuterTwist x) : x ∈ K :=
  Subgroup.subset_closure (show x ∈ base from Or.inr (Or.inr h))

theorem aa : a^2 ∈ K := Subgroup.subset_closure (show a^2 ∈ base from Or.inl rfl)
theorem bb : b^2 ∈ K := Subgroup.subset_closure (show b^2 ∈ base from Or.inr (Or.inl rfl))

theorem cc : c^2 ∈ K := by
  have h : a⁻¹ * around 3 * a ∈ K := by
    have ht := outer ((OuterTwist.full 4).conjugate a⁻¹)
    have hc := outer ((OuterTwist.complement 3).conjugate a⁻¹)
    change a⁻¹ * (addStrand 3 (fullTwist 3) * around 3) * (a⁻¹)⁻¹ ∈ K at ht
    convert K.mul_mem (K.inv_mem hc) ht using 1
    group
  have hm : around 3 = a * (b * c^2 * b) * a := by
    simp only [around,map_one,mul_one,map_mul,addStrand_generator,pow_two]
    rfl
  rw [hm,← mul_assoc,inv_mul_cancel_left,mul_assoc,← pow_two] at h
  have hbc : b * c^2 * b ∈ K := (K.mul_mem_cancel_right aa).mp h
  exact (K.mul_mem_cancel_right hbc).mp (outer complement)

theorem conjugate_pair {x y : GroupOn 4} (hx : x^2 ∈ K) (hy : y^2 ∈ K)
    (ht : OuterTwist (y^2 * (x * y^2 * x))) : x * y^2 * x⁻¹ ∈ K := by
  have he := (K.mul_mem_cancel_left hy).mp (outer ht)
  convert K.mul_mem he (K.inv_mem hx) using 1
  rw [pow_two x]
  group

theorem generator_cases (i : Fin (4-1)) :
    generator 4 i = a ∨ generator 4 i = b ∨ generator 4 i = c := by
  have h : i = ⟨0,by decide⟩ ∨ i = ⟨1,by decide⟩ ∨ i = ⟨2,by decide⟩ := by
    simp only [Fin.ext_iff]
    omega
  rcases h with h|h|h <;> subst i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem square (i : Fin (4-1)) : generator 4 i ^ 2 ∈ K := by
  rcases generator_cases i with e|e|e
  · rw [e]; exact aa
  · rw [e]; exact bb
  · rw [e]; exact cc

theorem conj_base (i : Fin (4-1)) (x : GroupOn 4) (hx : x ∈ base) :
    generator 4 i * x * (generator 4 i)⁻¹ ∈ K := by
  rcases hx with rfl | rfl | ho
  · rcases generator_cases i with e|e|e <;> rw [e]
    · convert aa using 1
      rw [pow_two]; group
    · exact conjugate_pair bb aa (by rw [swap ab]; exact other_end)
    · rw [(ac.symm.pow_right 2).eq,mul_inv_cancel_right]; exact aa
  · rcases generator_cases i with e|e|e <;> rw [e]
    · exact conjugate_pair aa bb other_end
    · convert bb using 1
      rw [pow_two]; group
    · exact conjugate_pair cc bb (by rw [swap bc]; exact complement)
  · exact outer (OuterTwist.conjugate ho _)

theorem normal : K.Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  have top : Subgroup.closure (Set.range (generator 4)) = ⊤ := by
    rw [generator,PresentedGroup.closure_range_of]
  rw [← top,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  let g := generator 4 i
  have inv : K ≤ K.comap (MulAut.conj g).toMonoidHom := by
    rw [K,Subgroup.closure_le]
    exact conj_base i
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨fun hx => inv hx,?_⟩
  intro hx
  have h : g * (g * x * g⁻¹) * g⁻¹ ∈ K := inv hx
  have s : g^2 ∈ K := square i
  convert K.mul_mem (K.mul_mem (K.inv_mem s) h) s using 1
  rw [pow_two]; group

theorem pure_le : (endpointPerm 4).ker ≤ K := by
  let := normal
  rw [pure_eq]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  exact square i

variable (r : ℕ)

def pair (i : Fin (4-1)) : Ordered r 4 :=
  projection r (endpointPerm 4).ker
    ⟨generator 4 i ^ 2,squares_le 4 (Subgroup.subset_normalClosure ⟨i,rfl⟩)⟩

/-- The twist around the two middle points. -/
abbrev zero := pair r ⟨1,by decide⟩

/-- The twist around the last pair, complementary to the initial pair. -/
abbrev one := pair r ⟨0,by decide⟩

theorem generate : Subgroup.closure (insert (zero r) (insert (one r) ∅)) = ⊤ := by
  let L := (endpointPerm 4).ker
  let T := Subgroup.closure (insert (zero r) (insert (one r) ∅))
  have le : L ≤ (T.comap (projection r L)).map L.subtype := by
    apply pure_le.trans
    rw [K,Subgroup.closure_le]
    rintro x (rfl|rfl|h)
    · have hx : one r ∈ T := Subgroup.subset_closure (Or.inr (Or.inl rfl))
      exact ⟨⟨a^2,squares_le 4 (Subgroup.subset_normalClosure ⟨⟨0,by decide⟩,rfl⟩)⟩,hx,rfl⟩
    · have hx : zero r ∈ T := Subgroup.subset_closure (Or.inl rfl)
      exact ⟨⟨b^2,squares_le 4 (Subgroup.subset_normalClosure ⟨⟨1,by decide⟩,rfl⟩)⟩,hx,rfl⟩
    · let t : L := ⟨x,(OuterTwist.disk h).pure⟩
      have ht : projection r L t = 1 := (QuotientGroup.eq_one_iff _).mpr (kill_outer r L _ h)
      exact ⟨t,show projection r L t ∈ T by rw [ht]; exact T.one_mem,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := projection_surjective r L x
  obtain ⟨z,hz,he⟩ := le y.property
  exact (show z = y from Subtype.ext he) ▸ (show projection r L z ∈ T from hz)

private theorem pair_disk : DiskTwist (c^2) := by
  have h := (DiskTwist.full 2).add.add
  simp only [fullTwist,around,map_one,mul_one,one_mul,map_mul,addStrand_generator] at h
  rw [pow_two]
  exact h

private theorem step {x y : GroupOn 4} (h : x*y*x = y*x*y)
    (hy : DiskTwist (y^2)) : DiskTwist (x^2) := by
  have ht := hy.conjugate (y*x)
  rwa [← conj_pow,← h,mul_assoc x y x,mul_inv_cancel_right] at ht

theorem disk (i : Fin (4-1)) : DiskTwist (generator 4 i ^ 2) := by
  have hb := step bc pair_disk
  rcases generator_cases i with e|e|e <;> rw [e]
  · exact step ab hb
  · exact hb
  · exact pair_disk

theorem pair_period (i : Fin (4-1)) : pair r i ^ r = 1 := by
  rw [pair,← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  let g : (endpointPerm 4).ker := ⟨_,(disk i).pure⟩
  by_cases h : OuterTwist g.val
  · exact (relations r _).pow_mem (kill_outer r _ g h) _
  · apply Subgroup.subset_normalClosure
    exact ⟨g,disk i,show g ^ exponent r _ g = g ^ r by rw [exponent,ite_eq_right h]⟩

end CatLib.Frobenius.Sphere.Four
